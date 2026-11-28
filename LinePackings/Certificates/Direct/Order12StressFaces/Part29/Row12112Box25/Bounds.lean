module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_25_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208405831975173, 208590549928640)))).map Grid.toRows)
def box12112_25_start : Option (Grid 12) := box12112_25_startRows.map Grid.ofRows
theorem box12112_25_start_eq : (some (angleStart row12112Pattern row12112Cuts (208405831975173, 208590549928640))) = box12112_25_start := by decide +kernel

def box12112_25_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_25_gram0_run0 : Option (Grid 12) := box12112_25_gram0_run0Rows.map Grid.ofRows
theorem box12112_25_gram0_run0_eq : (box12112_25_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_25_gram0_run0 := by decide +kernel

theorem box12112_25_gram0_run : box12112_25_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_25_gram0_run0 :=
  box12112_25_gram0_run0_eq

def box12112_25_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_run0 0 0 3 6 (19684409695659) false).map Grid.toRows)
def box12112_25_gram0_left : Option (Grid 12) := box12112_25_gram0_leftRows.map Grid.ofRows
theorem box12112_25_gram0_left_eq : splitChild? row12112Orientation.signs box12112_25_gram0_run0 0 0 3 6 (19684409695659) false = box12112_25_gram0_left := by decide +kernel

def box12112_25_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_run0 0 0 3 6 (19684409695659) true).map Grid.toRows)
def box12112_25_gram0_right : Option (Grid 12) := box12112_25_gram0_rightRows.map Grid.ofRows
theorem box12112_25_gram0_right_eq : splitChild? row12112Orientation.signs box12112_25_gram0_run0 0 0 3 6 (19684409695659) true = box12112_25_gram0_right := by decide +kernel

theorem box12112_25_gram1_run : box12112_25_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram0_left

def box12112_25_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_left 0 0 3 6 (-74768660420831) false).map Grid.toRows)
def box12112_25_gram1_left : Option (Grid 12) := box12112_25_gram1_leftRows.map Grid.ofRows
theorem box12112_25_gram1_left_eq : splitChild? row12112Orientation.signs box12112_25_gram0_left 0 0 3 6 (-74768660420831) false = box12112_25_gram1_left := by decide +kernel

def box12112_25_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_left 0 0 3 6 (-74768660420831) true).map Grid.toRows)
def box12112_25_gram1_right : Option (Grid 12) := box12112_25_gram1_rightRows.map Grid.ofRows
theorem box12112_25_gram1_right_eq : splitChild? row12112Orientation.signs box12112_25_gram0_left 0 0 3 6 (-74768660420831) true = box12112_25_gram1_right := by decide +kernel

theorem box12112_25_gram79_run : box12112_25_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1_right

def box12112_25_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1_right 0 0 2 8 (-117862767139859) false).map Grid.toRows)
def box12112_25_gram79_left : Option (Grid 12) := box12112_25_gram79_leftRows.map Grid.ofRows
theorem box12112_25_gram79_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1_right 0 0 2 8 (-117862767139859) false = box12112_25_gram79_left := by decide +kernel

def box12112_25_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1_right 0 0 2 8 (-117862767139859) true).map Grid.toRows)
def box12112_25_gram79_right : Option (Grid 12) := box12112_25_gram79_rightRows.map Grid.ofRows
theorem box12112_25_gram79_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1_right 0 0 2 8 (-117862767139859) true = box12112_25_gram79_right := by decide +kernel

def box12112_25_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram79_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_25_gram80_run0 : Option (Grid 12) := box12112_25_gram80_run0Rows.map Grid.ofRows
theorem box12112_25_gram80_run0_eq : (box12112_25_gram79_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_25_gram80_run0 := by decide +kernel

theorem box12112_25_gram80_run : box12112_25_gram79_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_25_gram80_run0 :=
  box12112_25_gram80_run0_eq

def box12112_25_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram80_run0 0 0 2 3 (77778685121952) false).map Grid.toRows)
def box12112_25_gram80_left : Option (Grid 12) := box12112_25_gram80_leftRows.map Grid.ofRows
theorem box12112_25_gram80_left_eq : splitChild? row12112Orientation.signs box12112_25_gram80_run0 0 0 2 3 (77778685121952) false = box12112_25_gram80_left := by decide +kernel

def box12112_25_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram80_run0 0 0 2 3 (77778685121952) true).map Grid.toRows)
def box12112_25_gram80_right : Option (Grid 12) := box12112_25_gram80_rightRows.map Grid.ofRows
theorem box12112_25_gram80_right_eq : splitChild? row12112Orientation.signs box12112_25_gram80_run0 0 0 2 3 (77778685121952) true = box12112_25_gram80_right := by decide +kernel

def box12112_25_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram80_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_25_gram81_run0 : Option (Grid 12) := box12112_25_gram81_run0Rows.map Grid.ofRows
theorem box12112_25_gram81_run0_eq : (box12112_25_gram80_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_25_gram81_run0 := by decide +kernel

theorem box12112_25_gram81_run : box12112_25_gram80_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_25_gram81_run0 :=
  box12112_25_gram81_run0_eq

def box12112_25_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram81_run0 0 0 3 6 (-27542125362586) false).map Grid.toRows)
def box12112_25_gram81_left : Option (Grid 12) := box12112_25_gram81_leftRows.map Grid.ofRows
theorem box12112_25_gram81_left_eq : splitChild? row12112Orientation.signs box12112_25_gram81_run0 0 0 3 6 (-27542125362586) false = box12112_25_gram81_left := by decide +kernel

def box12112_25_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram81_run0 0 0 3 6 (-27542125362586) true).map Grid.toRows)
def box12112_25_gram81_right : Option (Grid 12) := box12112_25_gram81_rightRows.map Grid.ofRows
theorem box12112_25_gram81_right_eq : splitChild? row12112Orientation.signs box12112_25_gram81_run0 0 0 3 6 (-27542125362586) true = box12112_25_gram81_right := by decide +kernel

theorem box12112_25_gram82_run : box12112_25_gram81_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram81_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram81_left

def box12112_25_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram81_left 0 0 2 8 (-161346065189231) false).map Grid.toRows)
def box12112_25_gram82_left : Option (Grid 12) := box12112_25_gram82_leftRows.map Grid.ofRows
theorem box12112_25_gram82_left_eq : splitChild? row12112Orientation.signs box12112_25_gram81_left 0 0 2 8 (-161346065189231) false = box12112_25_gram82_left := by decide +kernel

def box12112_25_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram81_left 0 0 2 8 (-161346065189231) true).map Grid.toRows)
def box12112_25_gram82_right : Option (Grid 12) := box12112_25_gram82_rightRows.map Grid.ofRows
theorem box12112_25_gram82_right_eq : splitChild? row12112Orientation.signs box12112_25_gram81_left 0 0 2 8 (-161346065189231) true = box12112_25_gram82_right := by decide +kernel

theorem box12112_25_gram98_run : box12112_25_gram82_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram82_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram82_right

def box12112_25_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram82_right 0 0 2 3 (52456834736515) false).map Grid.toRows)
def box12112_25_gram98_left : Option (Grid 12) := box12112_25_gram98_leftRows.map Grid.ofRows
theorem box12112_25_gram98_left_eq : splitChild? row12112Orientation.signs box12112_25_gram82_right 0 0 2 3 (52456834736515) false = box12112_25_gram98_left := by decide +kernel

def box12112_25_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram82_right 0 0 2 3 (52456834736515) true).map Grid.toRows)
def box12112_25_gram98_right : Option (Grid 12) := box12112_25_gram98_rightRows.map Grid.ofRows
theorem box12112_25_gram98_right_eq : splitChild? row12112Orientation.signs box12112_25_gram82_right 0 0 2 3 (52456834736515) true = box12112_25_gram98_right := by decide +kernel

def box12112_25_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram98_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_25_gram99_run0 : Option (Grid 12) := box12112_25_gram99_run0Rows.map Grid.ofRows
theorem box12112_25_gram99_run0_eq : (box12112_25_gram98_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_25_gram99_run0 := by decide +kernel

theorem box12112_25_gram99_run : box12112_25_gram98_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_25_gram99_run0 :=
  box12112_25_gram99_run0_eq

def box12112_25_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram99_run0 0 0 3 6 (-51155392891709) false).map Grid.toRows)
def box12112_25_gram99_left : Option (Grid 12) := box12112_25_gram99_leftRows.map Grid.ofRows
theorem box12112_25_gram99_left_eq : splitChild? row12112Orientation.signs box12112_25_gram99_run0 0 0 3 6 (-51155392891709) false = box12112_25_gram99_left := by decide +kernel

def box12112_25_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram99_run0 0 0 3 6 (-51155392891709) true).map Grid.toRows)
def box12112_25_gram99_right : Option (Grid 12) := box12112_25_gram99_rightRows.map Grid.ofRows
theorem box12112_25_gram99_right_eq : splitChild? row12112Orientation.signs box12112_25_gram99_run0 0 0 3 6 (-51155392891709) true = box12112_25_gram99_right := by decide +kernel

def box12112_25_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130))).map Grid.toRows)
def box12112_25_gram119_run0 : Option (Grid 12) := box12112_25_gram119_run0Rows.map Grid.ofRows
theorem box12112_25_gram119_run0_eq : (box12112_25_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130)) = box12112_25_gram119_run0 := by decide +kernel

theorem box12112_25_gram119_run : box12112_25_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130) = box12112_25_gram119_run0 :=
  box12112_25_gram119_run0_eq

def box12112_25_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_run0 0 0 2 8 (-139604416164545) false).map Grid.toRows)
def box12112_25_gram119_left : Option (Grid 12) := box12112_25_gram119_leftRows.map Grid.ofRows
theorem box12112_25_gram119_left_eq : splitChild? row12112Orientation.signs box12112_25_gram119_run0 0 0 2 8 (-139604416164545) false = box12112_25_gram119_left := by decide +kernel

def box12112_25_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_run0 0 0 2 8 (-139604416164545) true).map Grid.toRows)
def box12112_25_gram119_right : Option (Grid 12) := box12112_25_gram119_rightRows.map Grid.ofRows
theorem box12112_25_gram119_right_eq : splitChild? row12112Orientation.signs box12112_25_gram119_run0 0 0 2 8 (-139604416164545) true = box12112_25_gram119_right := by decide +kernel

def box12112_25_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram81_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_25_gram179_run0 : Option (Grid 12) := box12112_25_gram179_run0Rows.map Grid.ofRows
theorem box12112_25_gram179_run0_eq : (box12112_25_gram81_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_25_gram179_run0 := by decide +kernel

theorem box12112_25_gram179_run : box12112_25_gram81_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_25_gram179_run0 :=
  box12112_25_gram179_run0_eq

def box12112_25_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_run0 0 0 2 8 (-163226658534250) false).map Grid.toRows)
def box12112_25_gram179_left : Option (Grid 12) := box12112_25_gram179_leftRows.map Grid.ofRows
theorem box12112_25_gram179_left_eq : splitChild? row12112Orientation.signs box12112_25_gram179_run0 0 0 2 8 (-163226658534250) false = box12112_25_gram179_left := by decide +kernel

def box12112_25_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_run0 0 0 2 8 (-163226658534250) true).map Grid.toRows)
def box12112_25_gram179_right : Option (Grid 12) := box12112_25_gram179_rightRows.map Grid.ofRows
theorem box12112_25_gram179_right_eq : splitChild? row12112Orientation.signs box12112_25_gram179_run0 0 0 2 8 (-163226658534250) true = box12112_25_gram179_right := by decide +kernel

theorem box12112_25_gram221_run : box12112_25_gram179_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram179_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram179_right

def box12112_25_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_right 0 0 2 3 (52456834736515) false).map Grid.toRows)
def box12112_25_gram221_left : Option (Grid 12) := box12112_25_gram221_leftRows.map Grid.ofRows
theorem box12112_25_gram221_left_eq : splitChild? row12112Orientation.signs box12112_25_gram179_right 0 0 2 3 (52456834736515) false = box12112_25_gram221_left := by decide +kernel

def box12112_25_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_right 0 0 2 3 (52456834736515) true).map Grid.toRows)
def box12112_25_gram221_right : Option (Grid 12) := box12112_25_gram221_rightRows.map Grid.ofRows
theorem box12112_25_gram221_right_eq : splitChild? row12112Orientation.signs box12112_25_gram179_right 0 0 2 3 (52456834736515) true = box12112_25_gram221_right := by decide +kernel

def box12112_25_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram221_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_25_gram222_run0 : Option (Grid 12) := box12112_25_gram222_run0Rows.map Grid.ofRows
theorem box12112_25_gram222_run0_eq : (box12112_25_gram221_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram222_run0 := by decide +kernel

theorem box12112_25_gram222_run : box12112_25_gram221_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram222_run0 :=
  box12112_25_gram222_run0_eq

def box12112_25_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram222_run0 0 0 3 6 (-3928857833464) false).map Grid.toRows)
def box12112_25_gram222_left : Option (Grid 12) := box12112_25_gram222_leftRows.map Grid.ofRows
theorem box12112_25_gram222_left_eq : splitChild? row12112Orientation.signs box12112_25_gram222_run0 0 0 3 6 (-3928857833464) false = box12112_25_gram222_left := by decide +kernel

def box12112_25_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram222_run0 0 0 3 6 (-3928857833464) true).map Grid.toRows)
def box12112_25_gram222_right : Option (Grid 12) := box12112_25_gram222_rightRows.map Grid.ofRows
theorem box12112_25_gram222_right_eq : splitChild? row12112Orientation.signs box12112_25_gram222_run0 0 0 3 6 (-3928857833464) true = box12112_25_gram222_right := by decide +kernel

def box12112_25_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram222_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_25_gram223_run0 : Option (Grid 12) := box12112_25_gram223_run0Rows.map Grid.ofRows
theorem box12112_25_gram223_run0_eq : (box12112_25_gram222_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_25_gram223_run0 := by decide +kernel

theorem box12112_25_gram223_run : box12112_25_gram222_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_25_gram223_run0 :=
  box12112_25_gram223_run0_eq

def box12112_25_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
def box12112_25_gram223_left : Option (Grid 12) := box12112_25_gram223_leftRows.map Grid.ofRows
theorem box12112_25_gram223_left_eq : splitChild? row12112Orientation.signs box12112_25_gram223_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram223_left := by decide +kernel

def box12112_25_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
def box12112_25_gram223_right : Option (Grid 12) := box12112_25_gram223_rightRows.map Grid.ofRows
theorem box12112_25_gram223_right_eq : splitChild? row12112Orientation.signs box12112_25_gram223_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram223_right := by decide +kernel

def box12112_25_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram79_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_25_gram379_run0 : Option (Grid 12) := box12112_25_gram379_run0Rows.map Grid.ofRows
theorem box12112_25_gram379_run0_eq : (box12112_25_gram79_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram379_run0 := by decide +kernel

theorem box12112_25_gram379_run : box12112_25_gram79_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram379_run0 :=
  box12112_25_gram379_run0_eq

def box12112_25_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram379_run0 0 0 2 3 (90788328797496) false).map Grid.toRows)
def box12112_25_gram379_left : Option (Grid 12) := box12112_25_gram379_leftRows.map Grid.ofRows
theorem box12112_25_gram379_left_eq : splitChild? row12112Orientation.signs box12112_25_gram379_run0 0 0 2 3 (90788328797496) false = box12112_25_gram379_left := by decide +kernel

def box12112_25_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram379_run0 0 0 2 3 (90788328797496) true).map Grid.toRows)
def box12112_25_gram379_right : Option (Grid 12) := box12112_25_gram379_rightRows.map Grid.ofRows
theorem box12112_25_gram379_right_eq : splitChild? row12112Orientation.signs box12112_25_gram379_run0 0 0 2 3 (90788328797496) true = box12112_25_gram379_right := by decide +kernel

def box12112_25_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram379_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_25_gram380_run0 : Option (Grid 12) := box12112_25_gram380_run0Rows.map Grid.ofRows
theorem box12112_25_gram380_run0_eq : (box12112_25_gram379_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_25_gram380_run0 := by decide +kernel

theorem box12112_25_gram380_run : box12112_25_gram379_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_25_gram380_run0 :=
  box12112_25_gram380_run0_eq

def box12112_25_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram380_run0 0 0 3 6 (-27542125362586) false).map Grid.toRows)
def box12112_25_gram380_left : Option (Grid 12) := box12112_25_gram380_leftRows.map Grid.ofRows
theorem box12112_25_gram380_left_eq : splitChild? row12112Orientation.signs box12112_25_gram380_run0 0 0 3 6 (-27542125362586) false = box12112_25_gram380_left := by decide +kernel

def box12112_25_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram380_run0 0 0 3 6 (-27542125362586) true).map Grid.toRows)
def box12112_25_gram380_right : Option (Grid 12) := box12112_25_gram380_rightRows.map Grid.ofRows
theorem box12112_25_gram380_right_eq : splitChild? row12112Orientation.signs box12112_25_gram380_run0 0 0 3 6 (-27542125362586) true = box12112_25_gram380_right := by decide +kernel

def box12112_25_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_25_gram381_run0 : Option (Grid 12) := box12112_25_gram381_run0Rows.map Grid.ofRows
theorem box12112_25_gram381_run0_eq : (box12112_25_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_25_gram381_run0 := by decide +kernel

theorem box12112_25_gram381_run : box12112_25_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_25_gram381_run0 :=
  box12112_25_gram381_run0_eq

def box12112_25_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram381_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
def box12112_25_gram381_left : Option (Grid 12) := box12112_25_gram381_leftRows.map Grid.ofRows
theorem box12112_25_gram381_left_eq : splitChild? row12112Orientation.signs box12112_25_gram381_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram381_left := by decide +kernel

def box12112_25_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram381_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
def box12112_25_gram381_right : Option (Grid 12) := box12112_25_gram381_rightRows.map Grid.ofRows
theorem box12112_25_gram381_right_eq : splitChild? row12112Orientation.signs box12112_25_gram381_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram381_right := by decide +kernel

theorem box12112_25_gram382_run : box12112_25_gram381_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram381_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram381_left

def box12112_25_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram381_left 0 0 2 3 (58961656574287) false).map Grid.toRows)
def box12112_25_gram382_left : Option (Grid 12) := box12112_25_gram382_leftRows.map Grid.ofRows
theorem box12112_25_gram382_left_eq : splitChild? row12112Orientation.signs box12112_25_gram381_left 0 0 2 3 (58961656574287) false = box12112_25_gram382_left := by decide +kernel

def box12112_25_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram381_left 0 0 2 3 (58961656574287) true).map Grid.toRows)
def box12112_25_gram382_right : Option (Grid 12) := box12112_25_gram382_rightRows.map Grid.ofRows
theorem box12112_25_gram382_right_eq : splitChild? row12112Orientation.signs box12112_25_gram381_left 0 0 2 3 (58961656574287) true = box12112_25_gram382_right := by decide +kernel

def box12112_25_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram380_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
def box12112_25_gram474_run0 : Option (Grid 12) := box12112_25_gram474_run0Rows.map Grid.ofRows
theorem box12112_25_gram474_run0_eq : (box12112_25_gram380_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_25_gram474_run0 := by decide +kernel

theorem box12112_25_gram474_run : box12112_25_gram380_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_25_gram474_run0 :=
  box12112_25_gram474_run0_eq

def box12112_25_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram474_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
def box12112_25_gram474_left : Option (Grid 12) := box12112_25_gram474_leftRows.map Grid.ofRows
theorem box12112_25_gram474_left_eq : splitChild? row12112Orientation.signs box12112_25_gram474_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram474_left := by decide +kernel

def box12112_25_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram474_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
def box12112_25_gram474_right : Option (Grid 12) := box12112_25_gram474_rightRows.map Grid.ofRows
theorem box12112_25_gram474_right_eq : splitChild? row12112Orientation.signs box12112_25_gram474_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram474_right := by decide +kernel

theorem box12112_25_gram475_run : box12112_25_gram474_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram474_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram474_left

def box12112_25_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram474_left 0 0 2 3 (58961656574287) false).map Grid.toRows)
def box12112_25_gram475_left : Option (Grid 12) := box12112_25_gram475_leftRows.map Grid.ofRows
theorem box12112_25_gram475_left_eq : splitChild? row12112Orientation.signs box12112_25_gram474_left 0 0 2 3 (58961656574287) false = box12112_25_gram475_left := by decide +kernel

def box12112_25_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram474_left 0 0 2 3 (58961656574287) true).map Grid.toRows)
def box12112_25_gram475_right : Option (Grid 12) := box12112_25_gram475_rightRows.map Grid.ofRows
theorem box12112_25_gram475_right_eq : splitChild? row12112Orientation.signs box12112_25_gram474_left 0 0 2 3 (58961656574287) true = box12112_25_gram475_right := by decide +kernel

def box12112_25_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram475_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_25_gram493_run0 : Option (Grid 12) := box12112_25_gram493_run0Rows.map Grid.ofRows
theorem box12112_25_gram493_run0_eq : (box12112_25_gram475_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_25_gram493_run0 := by decide +kernel

theorem box12112_25_gram493_run : box12112_25_gram475_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_25_gram493_run0 :=
  box12112_25_gram493_run0_eq

def box12112_25_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram493_run0 0 0 3 6 (-3928857833464) false).map Grid.toRows)
def box12112_25_gram493_left : Option (Grid 12) := box12112_25_gram493_leftRows.map Grid.ofRows
theorem box12112_25_gram493_left_eq : splitChild? row12112Orientation.signs box12112_25_gram493_run0 0 0 3 6 (-3928857833464) false = box12112_25_gram493_left := by decide +kernel

def box12112_25_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram493_run0 0 0 3 6 (-3928857833464) true).map Grid.toRows)
def box12112_25_gram493_right : Option (Grid 12) := box12112_25_gram493_rightRows.map Grid.ofRows
theorem box12112_25_gram493_right_eq : splitChild? row12112Orientation.signs box12112_25_gram493_run0 0 0 3 6 (-3928857833464) true = box12112_25_gram493_right := by decide +kernel

theorem box12112_25_gram622_run : box12112_25_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram0_right

def box12112_25_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_right 0 0 3 6 (114137479812149) false).map Grid.toRows)
def box12112_25_gram622_left : Option (Grid 12) := box12112_25_gram622_leftRows.map Grid.ofRows
theorem box12112_25_gram622_left_eq : splitChild? row12112Orientation.signs box12112_25_gram0_right 0 0 3 6 (114137479812149) false = box12112_25_gram622_left := by decide +kernel

def box12112_25_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram0_right 0 0 3 6 (114137479812149) true).map Grid.toRows)
def box12112_25_gram622_right : Option (Grid 12) := box12112_25_gram622_rightRows.map Grid.ofRows
theorem box12112_25_gram622_right_eq : splitChild? row12112Orientation.signs box12112_25_gram0_right 0 0 3 6 (114137479812149) true = box12112_25_gram622_right := by decide +kernel

theorem box12112_25_gram623_run : box12112_25_gram622_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram622_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram622_left

def box12112_25_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram622_left 0 0 2 8 (-117862767139859) false).map Grid.toRows)
def box12112_25_gram623_left : Option (Grid 12) := box12112_25_gram623_leftRows.map Grid.ofRows
theorem box12112_25_gram623_left_eq : splitChild? row12112Orientation.signs box12112_25_gram622_left 0 0 2 8 (-117862767139859) false = box12112_25_gram623_left := by decide +kernel

def box12112_25_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram622_left 0 0 2 8 (-117862767139859) true).map Grid.toRows)
def box12112_25_gram623_right : Option (Grid 12) := box12112_25_gram623_rightRows.map Grid.ofRows
theorem box12112_25_gram623_right_eq : splitChild? row12112Orientation.signs box12112_25_gram622_left 0 0 2 8 (-117862767139859) true = box12112_25_gram623_right := by decide +kernel

def box12112_25_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram623_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_25_gram624_run0 : Option (Grid 12) := box12112_25_gram624_run0Rows.map Grid.ofRows
theorem box12112_25_gram624_run0_eq : (box12112_25_gram623_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_25_gram624_run0 := by decide +kernel

theorem box12112_25_gram624_run : box12112_25_gram623_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_25_gram624_run0 :=
  box12112_25_gram624_run0_eq

def box12112_25_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram624_run0 0 0 2 3 (77778685121952) false).map Grid.toRows)
def box12112_25_gram624_left : Option (Grid 12) := box12112_25_gram624_leftRows.map Grid.ofRows
theorem box12112_25_gram624_left_eq : splitChild? row12112Orientation.signs box12112_25_gram624_run0 0 0 2 3 (77778685121952) false = box12112_25_gram624_left := by decide +kernel

def box12112_25_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram624_run0 0 0 2 3 (77778685121952) true).map Grid.toRows)
def box12112_25_gram624_right : Option (Grid 12) := box12112_25_gram624_rightRows.map Grid.ofRows
theorem box12112_25_gram624_right_eq : splitChild? row12112Orientation.signs box12112_25_gram624_run0 0 0 2 3 (77778685121952) true = box12112_25_gram624_right := by decide +kernel

theorem box12112_25_gram625_run : box12112_25_gram624_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram624_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram624_left

def box12112_25_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram624_left 0 0 3 6 (66910944753904) false).map Grid.toRows)
def box12112_25_gram625_left : Option (Grid 12) := box12112_25_gram625_leftRows.map Grid.ofRows
theorem box12112_25_gram625_left_eq : splitChild? row12112Orientation.signs box12112_25_gram624_left 0 0 3 6 (66910944753904) false = box12112_25_gram625_left := by decide +kernel

def box12112_25_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram624_left 0 0 3 6 (66910944753904) true).map Grid.toRows)
def box12112_25_gram625_right : Option (Grid 12) := box12112_25_gram625_rightRows.map Grid.ofRows
theorem box12112_25_gram625_right_eq : splitChild? row12112Orientation.signs box12112_25_gram624_left 0 0 3 6 (66910944753904) true = box12112_25_gram625_right := by decide +kernel

def box12112_25_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram625_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_25_gram626_run0 : Option (Grid 12) := box12112_25_gram626_run0Rows.map Grid.ofRows
theorem box12112_25_gram626_run0_eq : (box12112_25_gram625_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_25_gram626_run0 := by decide +kernel

theorem box12112_25_gram626_run : box12112_25_gram625_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_25_gram626_run0 :=
  box12112_25_gram626_run0_eq

def box12112_25_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_run0 0 0 2 8 (-163226658534250) false).map Grid.toRows)
def box12112_25_gram626_left : Option (Grid 12) := box12112_25_gram626_leftRows.map Grid.ofRows
theorem box12112_25_gram626_left_eq : splitChild? row12112Orientation.signs box12112_25_gram626_run0 0 0 2 8 (-163226658534250) false = box12112_25_gram626_left := by decide +kernel

def box12112_25_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_run0 0 0 2 8 (-163226658534250) true).map Grid.toRows)
def box12112_25_gram626_right : Option (Grid 12) := box12112_25_gram626_rightRows.map Grid.ofRows
theorem box12112_25_gram626_right_eq : splitChild? row12112Orientation.signs box12112_25_gram626_run0 0 0 2 8 (-163226658534250) true = box12112_25_gram626_right := by decide +kernel

theorem box12112_25_gram658_run : box12112_25_gram626_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram626_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram626_right

def box12112_25_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_right 0 0 2 3 (52456834736515) false).map Grid.toRows)
def box12112_25_gram658_left : Option (Grid 12) := box12112_25_gram658_leftRows.map Grid.ofRows
theorem box12112_25_gram658_left_eq : splitChild? row12112Orientation.signs box12112_25_gram626_right 0 0 2 3 (52456834736515) false = box12112_25_gram658_left := by decide +kernel

def box12112_25_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_right 0 0 2 3 (52456834736515) true).map Grid.toRows)
def box12112_25_gram658_right : Option (Grid 12) := box12112_25_gram658_rightRows.map Grid.ofRows
theorem box12112_25_gram658_right_eq : splitChild? row12112Orientation.signs box12112_25_gram626_right 0 0 2 3 (52456834736515) true = box12112_25_gram658_right := by decide +kernel

def box12112_25_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram658_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_25_gram659_run0 : Option (Grid 12) := box12112_25_gram659_run0Rows.map Grid.ofRows
theorem box12112_25_gram659_run0_eq : (box12112_25_gram658_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram659_run0 := by decide +kernel

theorem box12112_25_gram659_run : box12112_25_gram658_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram659_run0 :=
  box12112_25_gram659_run0_eq

def box12112_25_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram659_run0 0 0 3 6 (43297677224781) false).map Grid.toRows)
def box12112_25_gram659_left : Option (Grid 12) := box12112_25_gram659_leftRows.map Grid.ofRows
theorem box12112_25_gram659_left_eq : splitChild? row12112Orientation.signs box12112_25_gram659_run0 0 0 3 6 (43297677224781) false = box12112_25_gram659_left := by decide +kernel

def box12112_25_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram659_run0 0 0 3 6 (43297677224781) true).map Grid.toRows)
def box12112_25_gram659_right : Option (Grid 12) := box12112_25_gram659_rightRows.map Grid.ofRows
theorem box12112_25_gram659_right_eq : splitChild? row12112Orientation.signs box12112_25_gram659_run0 0 0 3 6 (43297677224781) true = box12112_25_gram659_right := by decide +kernel

def box12112_25_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram658_right.bind (run row12112Orientation.signs 3 0x728342532130))).map Grid.toRows)
def box12112_25_gram726_run0 : Option (Grid 12) := box12112_25_gram726_run0Rows.map Grid.ofRows
theorem box12112_25_gram726_run0_eq : (box12112_25_gram658_right.bind (run row12112Orientation.signs 3 0x728342532130)) = box12112_25_gram726_run0 := by decide +kernel

theorem box12112_25_gram726_run : box12112_25_gram658_right.bind (run row12112Orientation.signs 3 0x728342532130) = box12112_25_gram726_run0 :=
  box12112_25_gram726_run0_eq

def box12112_25_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram726_run0 0 0 3 6 (43297677224781) false).map Grid.toRows)
def box12112_25_gram726_left : Option (Grid 12) := box12112_25_gram726_leftRows.map Grid.ofRows
theorem box12112_25_gram726_left_eq : splitChild? row12112Orientation.signs box12112_25_gram726_run0 0 0 3 6 (43297677224781) false = box12112_25_gram726_left := by decide +kernel

def box12112_25_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram726_run0 0 0 3 6 (43297677224781) true).map Grid.toRows)
def box12112_25_gram726_right : Option (Grid 12) := box12112_25_gram726_rightRows.map Grid.ofRows
theorem box12112_25_gram726_right_eq : splitChild? row12112Orientation.signs box12112_25_gram726_run0 0 0 3 6 (43297677224781) true = box12112_25_gram726_right := by decide +kernel

def box12112_25_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram625_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_25_gram793_run0 : Option (Grid 12) := box12112_25_gram793_run0Rows.map Grid.ofRows
theorem box12112_25_gram793_run0_eq : (box12112_25_gram625_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_25_gram793_run0 := by decide +kernel

theorem box12112_25_gram793_run : box12112_25_gram625_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_25_gram793_run0 :=
  box12112_25_gram793_run0_eq

def box12112_25_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram793_run0 0 0 2 8 (-163226658534250) false).map Grid.toRows)
def box12112_25_gram793_left : Option (Grid 12) := box12112_25_gram793_leftRows.map Grid.ofRows
theorem box12112_25_gram793_left_eq : splitChild? row12112Orientation.signs box12112_25_gram793_run0 0 0 2 8 (-163226658534250) false = box12112_25_gram793_left := by decide +kernel

def box12112_25_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram793_run0 0 0 2 8 (-163226658534250) true).map Grid.toRows)
def box12112_25_gram793_right : Option (Grid 12) := box12112_25_gram793_rightRows.map Grid.ofRows
theorem box12112_25_gram793_right_eq : splitChild? row12112Orientation.signs box12112_25_gram793_run0 0 0 2 8 (-163226658534250) true = box12112_25_gram793_right := by decide +kernel

def box12112_25_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram793_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_25_gram815_run0 : Option (Grid 12) := box12112_25_gram815_run0Rows.map Grid.ofRows
theorem box12112_25_gram815_run0_eq : (box12112_25_gram793_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_25_gram815_run0 := by decide +kernel

theorem box12112_25_gram815_run : box12112_25_gram793_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_25_gram815_run0 :=
  box12112_25_gram815_run0_eq

def box12112_25_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram815_run0 0 0 2 3 (52456834736515) false).map Grid.toRows)
def box12112_25_gram815_left : Option (Grid 12) := box12112_25_gram815_leftRows.map Grid.ofRows
theorem box12112_25_gram815_left_eq : splitChild? row12112Orientation.signs box12112_25_gram815_run0 0 0 2 3 (52456834736515) false = box12112_25_gram815_left := by decide +kernel

def box12112_25_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram815_run0 0 0 2 3 (52456834736515) true).map Grid.toRows)
def box12112_25_gram815_right : Option (Grid 12) := box12112_25_gram815_rightRows.map Grid.ofRows
theorem box12112_25_gram815_right_eq : splitChild? row12112Orientation.signs box12112_25_gram815_run0 0 0 2 3 (52456834736515) true = box12112_25_gram815_right := by decide +kernel

def box12112_25_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram815_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_25_gram825_run0 : Option (Grid 12) := box12112_25_gram825_run0Rows.map Grid.ofRows
theorem box12112_25_gram825_run0_eq : (box12112_25_gram815_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram825_run0 := by decide +kernel

theorem box12112_25_gram825_run : box12112_25_gram815_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram825_run0 :=
  box12112_25_gram825_run0_eq

def box12112_25_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram825_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
def box12112_25_gram825_left : Option (Grid 12) := box12112_25_gram825_leftRows.map Grid.ofRows
theorem box12112_25_gram825_left_eq : splitChild? row12112Orientation.signs box12112_25_gram825_run0 0 0 3 6 (90524212283026) false = box12112_25_gram825_left := by decide +kernel

def box12112_25_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram825_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
def box12112_25_gram825_right : Option (Grid 12) := box12112_25_gram825_rightRows.map Grid.ofRows
theorem box12112_25_gram825_right_eq : splitChild? row12112Orientation.signs box12112_25_gram825_run0 0 0 3 6 (90524212283026) true = box12112_25_gram825_right := by decide +kernel

def box12112_25_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram623_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_25_gram901_run0 : Option (Grid 12) := box12112_25_gram901_run0Rows.map Grid.ofRows
theorem box12112_25_gram901_run0_eq : (box12112_25_gram623_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram901_run0 := by decide +kernel

theorem box12112_25_gram901_run : box12112_25_gram623_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram901_run0 :=
  box12112_25_gram901_run0_eq

def box12112_25_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram901_run0 0 0 2 3 (90959104990691) false).map Grid.toRows)
def box12112_25_gram901_left : Option (Grid 12) := box12112_25_gram901_leftRows.map Grid.ofRows
theorem box12112_25_gram901_left_eq : splitChild? row12112Orientation.signs box12112_25_gram901_run0 0 0 2 3 (90959104990691) false = box12112_25_gram901_left := by decide +kernel

def box12112_25_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram901_run0 0 0 2 3 (90959104990691) true).map Grid.toRows)
def box12112_25_gram901_right : Option (Grid 12) := box12112_25_gram901_rightRows.map Grid.ofRows
theorem box12112_25_gram901_right_eq : splitChild? row12112Orientation.signs box12112_25_gram901_run0 0 0 2 3 (90959104990691) true = box12112_25_gram901_right := by decide +kernel

theorem box12112_25_gram902_run : box12112_25_gram901_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram901_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram901_left

def box12112_25_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram901_left 0 0 3 6 (66910944753904) false).map Grid.toRows)
def box12112_25_gram902_left : Option (Grid 12) := box12112_25_gram902_leftRows.map Grid.ofRows
theorem box12112_25_gram902_left_eq : splitChild? row12112Orientation.signs box12112_25_gram901_left 0 0 3 6 (66910944753904) false = box12112_25_gram902_left := by decide +kernel

def box12112_25_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram901_left 0 0 3 6 (66910944753904) true).map Grid.toRows)
def box12112_25_gram902_right : Option (Grid 12) := box12112_25_gram902_rightRows.map Grid.ofRows
theorem box12112_25_gram902_right_eq : splitChild? row12112Orientation.signs box12112_25_gram901_left 0 0 3 6 (66910944753904) true = box12112_25_gram902_right := by decide +kernel

def box12112_25_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram902_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_25_gram903_run0 : Option (Grid 12) := box12112_25_gram903_run0Rows.map Grid.ofRows
theorem box12112_25_gram903_run0_eq : (box12112_25_gram902_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_25_gram903_run0 := by decide +kernel

theorem box12112_25_gram903_run : box12112_25_gram902_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_25_gram903_run0 :=
  box12112_25_gram903_run0_eq

def box12112_25_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram903_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
def box12112_25_gram903_left : Option (Grid 12) := box12112_25_gram903_leftRows.map Grid.ofRows
theorem box12112_25_gram903_left_eq : splitChild? row12112Orientation.signs box12112_25_gram903_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram903_left := by decide +kernel

def box12112_25_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram903_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
def box12112_25_gram903_right : Option (Grid 12) := box12112_25_gram903_rightRows.map Grid.ofRows
theorem box12112_25_gram903_right_eq : splitChild? row12112Orientation.signs box12112_25_gram903_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram903_right := by decide +kernel

theorem box12112_25_gram904_run : box12112_25_gram903_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram903_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram903_left

def box12112_25_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram903_left 0 0 2 3 (59047044670884) false).map Grid.toRows)
def box12112_25_gram904_left : Option (Grid 12) := box12112_25_gram904_leftRows.map Grid.ofRows
theorem box12112_25_gram904_left_eq : splitChild? row12112Orientation.signs box12112_25_gram903_left 0 0 2 3 (59047044670884) false = box12112_25_gram904_left := by decide +kernel

def box12112_25_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram903_left 0 0 2 3 (59047044670884) true).map Grid.toRows)
def box12112_25_gram904_right : Option (Grid 12) := box12112_25_gram904_rightRows.map Grid.ofRows
theorem box12112_25_gram904_right_eq : splitChild? row12112Orientation.signs box12112_25_gram903_left 0 0 2 3 (59047044670884) true = box12112_25_gram904_right := by decide +kernel

theorem box12112_25_gram908_run : box12112_25_gram904_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram904_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram904_right

def box12112_25_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram904_right 0 0 3 6 (43297677224781) false).map Grid.toRows)
def box12112_25_gram908_left : Option (Grid 12) := box12112_25_gram908_leftRows.map Grid.ofRows
theorem box12112_25_gram908_left_eq : splitChild? row12112Orientation.signs box12112_25_gram904_right 0 0 3 6 (43297677224781) false = box12112_25_gram908_left := by decide +kernel

def box12112_25_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram904_right 0 0 3 6 (43297677224781) true).map Grid.toRows)
def box12112_25_gram908_right : Option (Grid 12) := box12112_25_gram908_rightRows.map Grid.ofRows
theorem box12112_25_gram908_right_eq : splitChild? row12112Orientation.signs box12112_25_gram904_right 0 0 3 6 (43297677224781) true = box12112_25_gram908_right := by decide +kernel

theorem box12112_25_gram1068_run : box12112_25_gram622_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram622_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram622_right

def box12112_25_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram622_right 0 0 2 8 (-117862767139859) false).map Grid.toRows)
def box12112_25_gram1068_left : Option (Grid 12) := box12112_25_gram1068_leftRows.map Grid.ofRows
theorem box12112_25_gram1068_left_eq : splitChild? row12112Orientation.signs box12112_25_gram622_right 0 0 2 8 (-117862767139859) false = box12112_25_gram1068_left := by decide +kernel

def box12112_25_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram622_right 0 0 2 8 (-117862767139859) true).map Grid.toRows)
def box12112_25_gram1068_right : Option (Grid 12) := box12112_25_gram1068_rightRows.map Grid.ofRows
theorem box12112_25_gram1068_right_eq : splitChild? row12112Orientation.signs box12112_25_gram622_right 0 0 2 8 (-117862767139859) true = box12112_25_gram1068_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
