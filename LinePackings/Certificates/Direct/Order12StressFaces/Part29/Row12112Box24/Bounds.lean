module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_24_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208221114021707, 208405831975173)))).map Grid.toRows)
def box12112_24_start : Option (Grid 12) := box12112_24_startRows.map Grid.ofRows
theorem box12112_24_start_eq : (some (angleStart row12112Pattern row12112Cuts (208221114021707, 208405831975173))) = box12112_24_start := by decide +kernel

def box12112_24_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_24_gram0_run0 : Option (Grid 12) := box12112_24_gram0_run0Rows.map Grid.ofRows
theorem box12112_24_gram0_run0_eq : (box12112_24_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_24_gram0_run0 := by decide +kernel

theorem box12112_24_gram0_run : box12112_24_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_24_gram0_run0 :=
  box12112_24_gram0_run0_eq

def box12112_24_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_run0 0 0 3 6 (19262813416483) false).map Grid.toRows)
def box12112_24_gram0_left : Option (Grid 12) := box12112_24_gram0_leftRows.map Grid.ofRows
theorem box12112_24_gram0_left_eq : splitChild? row12112Orientation.signs box12112_24_gram0_run0 0 0 3 6 (19262813416483) false = box12112_24_gram0_left := by decide +kernel

def box12112_24_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_run0 0 0 3 6 (19262813416483) true).map Grid.toRows)
def box12112_24_gram0_right : Option (Grid 12) := box12112_24_gram0_rightRows.map Grid.ofRows
theorem box12112_24_gram0_right_eq : splitChild? row12112Orientation.signs box12112_24_gram0_run0 0 0 3 6 (19262813416483) true = box12112_24_gram0_right := by decide +kernel

theorem box12112_24_gram1_run : box12112_24_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram0_left

def box12112_24_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_left 0 0 3 6 (-75308695862862) false).map Grid.toRows)
def box12112_24_gram1_left : Option (Grid 12) := box12112_24_gram1_leftRows.map Grid.ofRows
theorem box12112_24_gram1_left_eq : splitChild? row12112Orientation.signs box12112_24_gram0_left 0 0 3 6 (-75308695862862) false = box12112_24_gram1_left := by decide +kernel

def box12112_24_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_left 0 0 3 6 (-75308695862862) true).map Grid.toRows)
def box12112_24_gram1_right : Option (Grid 12) := box12112_24_gram1_rightRows.map Grid.ofRows
theorem box12112_24_gram1_right_eq : splitChild? row12112Orientation.signs box12112_24_gram0_left 0 0 3 6 (-75308695862862) true = box12112_24_gram1_right := by decide +kernel

theorem box12112_24_gram79_run : box12112_24_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1_right

def box12112_24_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1_right 0 0 2 8 (-117496996729816) false).map Grid.toRows)
def box12112_24_gram79_left : Option (Grid 12) := box12112_24_gram79_leftRows.map Grid.ofRows
theorem box12112_24_gram79_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1_right 0 0 2 8 (-117496996729816) false = box12112_24_gram79_left := by decide +kernel

def box12112_24_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1_right 0 0 2 8 (-117496996729816) true).map Grid.toRows)
def box12112_24_gram79_right : Option (Grid 12) := box12112_24_gram79_rightRows.map Grid.ofRows
theorem box12112_24_gram79_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1_right 0 0 2 8 (-117496996729816) true = box12112_24_gram79_right := by decide +kernel

def box12112_24_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram79_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_24_gram80_run0 : Option (Grid 12) := box12112_24_gram80_run0Rows.map Grid.ofRows
theorem box12112_24_gram80_run0_eq : (box12112_24_gram79_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_24_gram80_run0 := by decide +kernel

theorem box12112_24_gram80_run : box12112_24_gram79_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_24_gram80_run0 :=
  box12112_24_gram80_run0_eq

def box12112_24_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram80_run0 0 0 2 3 (77785585986296) false).map Grid.toRows)
def box12112_24_gram80_left : Option (Grid 12) := box12112_24_gram80_leftRows.map Grid.ofRows
theorem box12112_24_gram80_left_eq : splitChild? row12112Orientation.signs box12112_24_gram80_run0 0 0 2 3 (77785585986296) false = box12112_24_gram80_left := by decide +kernel

def box12112_24_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram80_run0 0 0 2 3 (77785585986296) true).map Grid.toRows)
def box12112_24_gram80_right : Option (Grid 12) := box12112_24_gram80_rightRows.map Grid.ofRows
theorem box12112_24_gram80_right_eq : splitChild? row12112Orientation.signs box12112_24_gram80_run0 0 0 2 3 (77785585986296) true = box12112_24_gram80_right := by decide +kernel

def box12112_24_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram80_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_24_gram81_run0 : Option (Grid 12) := box12112_24_gram81_run0Rows.map Grid.ofRows
theorem box12112_24_gram81_run0_eq : (box12112_24_gram80_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_24_gram81_run0 := by decide +kernel

theorem box12112_24_gram81_run : box12112_24_gram80_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_24_gram81_run0 :=
  box12112_24_gram81_run0_eq

def box12112_24_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram81_run0 0 0 3 6 (-28022941223190) false).map Grid.toRows)
def box12112_24_gram81_left : Option (Grid 12) := box12112_24_gram81_leftRows.map Grid.ofRows
theorem box12112_24_gram81_left_eq : splitChild? row12112Orientation.signs box12112_24_gram81_run0 0 0 3 6 (-28022941223190) false = box12112_24_gram81_left := by decide +kernel

def box12112_24_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram81_run0 0 0 3 6 (-28022941223190) true).map Grid.toRows)
def box12112_24_gram81_right : Option (Grid 12) := box12112_24_gram81_rightRows.map Grid.ofRows
theorem box12112_24_gram81_right_eq : splitChild? row12112Orientation.signs box12112_24_gram81_run0 0 0 3 6 (-28022941223190) true = box12112_24_gram81_right := by decide +kernel

theorem box12112_24_gram82_run : box12112_24_gram81_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram81_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram81_left

def box12112_24_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram81_left 0 0 2 8 (-161690458146702) false).map Grid.toRows)
def box12112_24_gram82_left : Option (Grid 12) := box12112_24_gram82_leftRows.map Grid.ofRows
theorem box12112_24_gram82_left_eq : splitChild? row12112Orientation.signs box12112_24_gram81_left 0 0 2 8 (-161690458146702) false = box12112_24_gram82_left := by decide +kernel

def box12112_24_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram81_left 0 0 2 8 (-161690458146702) true).map Grid.toRows)
def box12112_24_gram82_right : Option (Grid 12) := box12112_24_gram82_rightRows.map Grid.ofRows
theorem box12112_24_gram82_right_eq : splitChild? row12112Orientation.signs box12112_24_gram81_left 0 0 2 8 (-161690458146702) true = box12112_24_gram82_right := by decide +kernel

theorem box12112_24_gram98_run : box12112_24_gram82_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram82_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram82_right

def box12112_24_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram82_right 0 0 2 3 (52186873735377) false).map Grid.toRows)
def box12112_24_gram98_left : Option (Grid 12) := box12112_24_gram98_leftRows.map Grid.ofRows
theorem box12112_24_gram98_left_eq : splitChild? row12112Orientation.signs box12112_24_gram82_right 0 0 2 3 (52186873735377) false = box12112_24_gram98_left := by decide +kernel

def box12112_24_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram82_right 0 0 2 3 (52186873735377) true).map Grid.toRows)
def box12112_24_gram98_right : Option (Grid 12) := box12112_24_gram98_rightRows.map Grid.ofRows
theorem box12112_24_gram98_right_eq : splitChild? row12112Orientation.signs box12112_24_gram82_right 0 0 2 3 (52186873735377) true = box12112_24_gram98_right := by decide +kernel

def box12112_24_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram98_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_24_gram99_run0 : Option (Grid 12) := box12112_24_gram99_run0Rows.map Grid.ofRows
theorem box12112_24_gram99_run0_eq : (box12112_24_gram98_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_24_gram99_run0 := by decide +kernel

theorem box12112_24_gram99_run : box12112_24_gram98_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_24_gram99_run0 :=
  box12112_24_gram99_run0_eq

def box12112_24_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram99_run0 0 0 3 6 (-51665818543026) false).map Grid.toRows)
def box12112_24_gram99_left : Option (Grid 12) := box12112_24_gram99_leftRows.map Grid.ofRows
theorem box12112_24_gram99_left_eq : splitChild? row12112Orientation.signs box12112_24_gram99_run0 0 0 3 6 (-51665818543026) false = box12112_24_gram99_left := by decide +kernel

def box12112_24_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram99_run0 0 0 3 6 (-51665818543026) true).map Grid.toRows)
def box12112_24_gram99_right : Option (Grid 12) := box12112_24_gram99_rightRows.map Grid.ofRows
theorem box12112_24_gram99_right_eq : splitChild? row12112Orientation.signs box12112_24_gram99_run0 0 0 3 6 (-51665818543026) true = box12112_24_gram99_right := by decide +kernel

def box12112_24_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130))).map Grid.toRows)
def box12112_24_gram119_run0 : Option (Grid 12) := box12112_24_gram119_run0Rows.map Grid.ofRows
theorem box12112_24_gram119_run0_eq : (box12112_24_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130)) = box12112_24_gram119_run0 := by decide +kernel

theorem box12112_24_gram119_run : box12112_24_gram99_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130) = box12112_24_gram119_run0 :=
  box12112_24_gram119_run0_eq

def box12112_24_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_run0 0 0 2 8 (-139593727438259) false).map Grid.toRows)
def box12112_24_gram119_left : Option (Grid 12) := box12112_24_gram119_leftRows.map Grid.ofRows
theorem box12112_24_gram119_left_eq : splitChild? row12112Orientation.signs box12112_24_gram119_run0 0 0 2 8 (-139593727438259) false = box12112_24_gram119_left := by decide +kernel

def box12112_24_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_run0 0 0 2 8 (-139593727438259) true).map Grid.toRows)
def box12112_24_gram119_right : Option (Grid 12) := box12112_24_gram119_rightRows.map Grid.ofRows
theorem box12112_24_gram119_right_eq : splitChild? row12112Orientation.signs box12112_24_gram119_run0 0 0 2 8 (-139593727438259) true = box12112_24_gram119_right := by decide +kernel

def box12112_24_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram81_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_24_gram179_run0 : Option (Grid 12) := box12112_24_gram179_run0Rows.map Grid.ofRows
theorem box12112_24_gram179_run0_eq : (box12112_24_gram81_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_24_gram179_run0 := by decide +kernel

theorem box12112_24_gram179_run : box12112_24_gram81_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_24_gram179_run0 :=
  box12112_24_gram179_run0_eq

def box12112_24_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_run0 0 0 2 8 (-162951414352495) false).map Grid.toRows)
def box12112_24_gram179_left : Option (Grid 12) := box12112_24_gram179_leftRows.map Grid.ofRows
theorem box12112_24_gram179_left_eq : splitChild? row12112Orientation.signs box12112_24_gram179_run0 0 0 2 8 (-162951414352495) false = box12112_24_gram179_left := by decide +kernel

def box12112_24_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_run0 0 0 2 8 (-162951414352495) true).map Grid.toRows)
def box12112_24_gram179_right : Option (Grid 12) := box12112_24_gram179_rightRows.map Grid.ofRows
theorem box12112_24_gram179_right_eq : splitChild? row12112Orientation.signs box12112_24_gram179_run0 0 0 2 8 (-162951414352495) true = box12112_24_gram179_right := by decide +kernel

theorem box12112_24_gram223_run : box12112_24_gram179_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram179_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram179_right

def box12112_24_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_right 0 0 2 3 (52186873735377) false).map Grid.toRows)
def box12112_24_gram223_left : Option (Grid 12) := box12112_24_gram223_leftRows.map Grid.ofRows
theorem box12112_24_gram223_left_eq : splitChild? row12112Orientation.signs box12112_24_gram179_right 0 0 2 3 (52186873735377) false = box12112_24_gram223_left := by decide +kernel

def box12112_24_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_right 0 0 2 3 (52186873735377) true).map Grid.toRows)
def box12112_24_gram223_right : Option (Grid 12) := box12112_24_gram223_rightRows.map Grid.ofRows
theorem box12112_24_gram223_right_eq : splitChild? row12112Orientation.signs box12112_24_gram179_right 0 0 2 3 (52186873735377) true = box12112_24_gram223_right := by decide +kernel

def box12112_24_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram223_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_24_gram224_run0 : Option (Grid 12) := box12112_24_gram224_run0Rows.map Grid.ofRows
theorem box12112_24_gram224_run0_eq : (box12112_24_gram223_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram224_run0 := by decide +kernel

theorem box12112_24_gram224_run : box12112_24_gram223_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram224_run0 :=
  box12112_24_gram224_run0_eq

def box12112_24_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram224_run0 0 0 3 6 (-4380063903354) false).map Grid.toRows)
def box12112_24_gram224_left : Option (Grid 12) := box12112_24_gram224_leftRows.map Grid.ofRows
theorem box12112_24_gram224_left_eq : splitChild? row12112Orientation.signs box12112_24_gram224_run0 0 0 3 6 (-4380063903354) false = box12112_24_gram224_left := by decide +kernel

def box12112_24_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram224_run0 0 0 3 6 (-4380063903354) true).map Grid.toRows)
def box12112_24_gram224_right : Option (Grid 12) := box12112_24_gram224_rightRows.map Grid.ofRows
theorem box12112_24_gram224_right_eq : splitChild? row12112Orientation.signs box12112_24_gram224_run0 0 0 3 6 (-4380063903354) true = box12112_24_gram224_right := by decide +kernel

def box12112_24_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram224_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_24_gram225_run0 : Option (Grid 12) := box12112_24_gram225_run0Rows.map Grid.ofRows
theorem box12112_24_gram225_run0_eq : (box12112_24_gram224_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_24_gram225_run0 := by decide +kernel

theorem box12112_24_gram225_run : box12112_24_gram224_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_24_gram225_run0 :=
  box12112_24_gram225_run0_eq

def box12112_24_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
def box12112_24_gram225_left : Option (Grid 12) := box12112_24_gram225_leftRows.map Grid.ofRows
theorem box12112_24_gram225_left_eq : splitChild? row12112Orientation.signs box12112_24_gram225_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram225_left := by decide +kernel

def box12112_24_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
def box12112_24_gram225_right : Option (Grid 12) := box12112_24_gram225_rightRows.map Grid.ofRows
theorem box12112_24_gram225_right_eq : splitChild? row12112Orientation.signs box12112_24_gram225_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram225_right := by decide +kernel

def box12112_24_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram79_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_24_gram379_run0 : Option (Grid 12) := box12112_24_gram379_run0Rows.map Grid.ofRows
theorem box12112_24_gram379_run0_eq : (box12112_24_gram79_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram379_run0 := by decide +kernel

theorem box12112_24_gram379_run : box12112_24_gram79_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram379_run0 :=
  box12112_24_gram379_run0_eq

def box12112_24_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram379_run0 0 0 2 3 (90378151180915) false).map Grid.toRows)
def box12112_24_gram379_left : Option (Grid 12) := box12112_24_gram379_leftRows.map Grid.ofRows
theorem box12112_24_gram379_left_eq : splitChild? row12112Orientation.signs box12112_24_gram379_run0 0 0 2 3 (90378151180915) false = box12112_24_gram379_left := by decide +kernel

def box12112_24_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram379_run0 0 0 2 3 (90378151180915) true).map Grid.toRows)
def box12112_24_gram379_right : Option (Grid 12) := box12112_24_gram379_rightRows.map Grid.ofRows
theorem box12112_24_gram379_right_eq : splitChild? row12112Orientation.signs box12112_24_gram379_run0 0 0 2 3 (90378151180915) true = box12112_24_gram379_right := by decide +kernel

def box12112_24_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram379_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_24_gram380_run0 : Option (Grid 12) := box12112_24_gram380_run0Rows.map Grid.ofRows
theorem box12112_24_gram380_run0_eq : (box12112_24_gram379_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_24_gram380_run0 := by decide +kernel

theorem box12112_24_gram380_run : box12112_24_gram379_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_24_gram380_run0 :=
  box12112_24_gram380_run0_eq

def box12112_24_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram380_run0 0 0 3 6 (-28022941223190) false).map Grid.toRows)
def box12112_24_gram380_left : Option (Grid 12) := box12112_24_gram380_leftRows.map Grid.ofRows
theorem box12112_24_gram380_left_eq : splitChild? row12112Orientation.signs box12112_24_gram380_run0 0 0 3 6 (-28022941223190) false = box12112_24_gram380_left := by decide +kernel

def box12112_24_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram380_run0 0 0 3 6 (-28022941223190) true).map Grid.toRows)
def box12112_24_gram380_right : Option (Grid 12) := box12112_24_gram380_rightRows.map Grid.ofRows
theorem box12112_24_gram380_right_eq : splitChild? row12112Orientation.signs box12112_24_gram380_run0 0 0 3 6 (-28022941223190) true = box12112_24_gram380_right := by decide +kernel

def box12112_24_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_24_gram381_run0 : Option (Grid 12) := box12112_24_gram381_run0Rows.map Grid.ofRows
theorem box12112_24_gram381_run0_eq : (box12112_24_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_24_gram381_run0 := by decide +kernel

theorem box12112_24_gram381_run : box12112_24_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_24_gram381_run0 :=
  box12112_24_gram381_run0_eq

def box12112_24_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram381_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
def box12112_24_gram381_left : Option (Grid 12) := box12112_24_gram381_leftRows.map Grid.ofRows
theorem box12112_24_gram381_left_eq : splitChild? row12112Orientation.signs box12112_24_gram381_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram381_left := by decide +kernel

def box12112_24_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram381_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
def box12112_24_gram381_right : Option (Grid 12) := box12112_24_gram381_rightRows.map Grid.ofRows
theorem box12112_24_gram381_right_eq : splitChild? row12112Orientation.signs box12112_24_gram381_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram381_right := by decide +kernel

theorem box12112_24_gram382_run : box12112_24_gram381_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram381_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram381_left

def box12112_24_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram381_left 0 0 2 3 (58483156332686) false).map Grid.toRows)
def box12112_24_gram382_left : Option (Grid 12) := box12112_24_gram382_leftRows.map Grid.ofRows
theorem box12112_24_gram382_left_eq : splitChild? row12112Orientation.signs box12112_24_gram381_left 0 0 2 3 (58483156332686) false = box12112_24_gram382_left := by decide +kernel

def box12112_24_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram381_left 0 0 2 3 (58483156332686) true).map Grid.toRows)
def box12112_24_gram382_right : Option (Grid 12) := box12112_24_gram382_rightRows.map Grid.ofRows
theorem box12112_24_gram382_right_eq : splitChild? row12112Orientation.signs box12112_24_gram381_left 0 0 2 3 (58483156332686) true = box12112_24_gram382_right := by decide +kernel

def box12112_24_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram380_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
def box12112_24_gram474_run0 : Option (Grid 12) := box12112_24_gram474_run0Rows.map Grid.ofRows
theorem box12112_24_gram474_run0_eq : (box12112_24_gram380_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_24_gram474_run0 := by decide +kernel

theorem box12112_24_gram474_run : box12112_24_gram380_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_24_gram474_run0 :=
  box12112_24_gram474_run0_eq

def box12112_24_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram474_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
def box12112_24_gram474_left : Option (Grid 12) := box12112_24_gram474_leftRows.map Grid.ofRows
theorem box12112_24_gram474_left_eq : splitChild? row12112Orientation.signs box12112_24_gram474_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram474_left := by decide +kernel

def box12112_24_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram474_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
def box12112_24_gram474_right : Option (Grid 12) := box12112_24_gram474_rightRows.map Grid.ofRows
theorem box12112_24_gram474_right_eq : splitChild? row12112Orientation.signs box12112_24_gram474_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram474_right := by decide +kernel

theorem box12112_24_gram475_run : box12112_24_gram474_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram474_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram474_left

def box12112_24_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram474_left 0 0 2 3 (58483156332686) false).map Grid.toRows)
def box12112_24_gram475_left : Option (Grid 12) := box12112_24_gram475_leftRows.map Grid.ofRows
theorem box12112_24_gram475_left_eq : splitChild? row12112Orientation.signs box12112_24_gram474_left 0 0 2 3 (58483156332686) false = box12112_24_gram475_left := by decide +kernel

def box12112_24_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram474_left 0 0 2 3 (58483156332686) true).map Grid.toRows)
def box12112_24_gram475_right : Option (Grid 12) := box12112_24_gram475_rightRows.map Grid.ofRows
theorem box12112_24_gram475_right_eq : splitChild? row12112Orientation.signs box12112_24_gram474_left 0 0 2 3 (58483156332686) true = box12112_24_gram475_right := by decide +kernel

def box12112_24_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram475_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_24_gram491_run0 : Option (Grid 12) := box12112_24_gram491_run0Rows.map Grid.ofRows
theorem box12112_24_gram491_run0_eq : (box12112_24_gram475_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_24_gram491_run0 := by decide +kernel

theorem box12112_24_gram491_run : box12112_24_gram475_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_24_gram491_run0 :=
  box12112_24_gram491_run0_eq

def box12112_24_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram491_run0 0 0 3 6 (-4380063903354) false).map Grid.toRows)
def box12112_24_gram491_left : Option (Grid 12) := box12112_24_gram491_leftRows.map Grid.ofRows
theorem box12112_24_gram491_left_eq : splitChild? row12112Orientation.signs box12112_24_gram491_run0 0 0 3 6 (-4380063903354) false = box12112_24_gram491_left := by decide +kernel

def box12112_24_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram491_run0 0 0 3 6 (-4380063903354) true).map Grid.toRows)
def box12112_24_gram491_right : Option (Grid 12) := box12112_24_gram491_rightRows.map Grid.ofRows
theorem box12112_24_gram491_right_eq : splitChild? row12112Orientation.signs box12112_24_gram491_run0 0 0 3 6 (-4380063903354) true = box12112_24_gram491_right := by decide +kernel

theorem box12112_24_gram616_run : box12112_24_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram0_right

def box12112_24_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_right 0 0 3 6 (113834322695828) false).map Grid.toRows)
def box12112_24_gram616_left : Option (Grid 12) := box12112_24_gram616_leftRows.map Grid.ofRows
theorem box12112_24_gram616_left_eq : splitChild? row12112Orientation.signs box12112_24_gram0_right 0 0 3 6 (113834322695828) false = box12112_24_gram616_left := by decide +kernel

def box12112_24_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram0_right 0 0 3 6 (113834322695828) true).map Grid.toRows)
def box12112_24_gram616_right : Option (Grid 12) := box12112_24_gram616_rightRows.map Grid.ofRows
theorem box12112_24_gram616_right_eq : splitChild? row12112Orientation.signs box12112_24_gram0_right 0 0 3 6 (113834322695828) true = box12112_24_gram616_right := by decide +kernel

def box12112_24_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram616_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_24_gram617_run0 : Option (Grid 12) := box12112_24_gram617_run0Rows.map Grid.ofRows
theorem box12112_24_gram617_run0_eq : (box12112_24_gram616_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_24_gram617_run0 := by decide +kernel

theorem box12112_24_gram617_run : box12112_24_gram616_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_24_gram617_run0 :=
  box12112_24_gram617_run0_eq

def box12112_24_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram617_run0 0 0 2 8 (-117496996729816) false).map Grid.toRows)
def box12112_24_gram617_left : Option (Grid 12) := box12112_24_gram617_leftRows.map Grid.ofRows
theorem box12112_24_gram617_left_eq : splitChild? row12112Orientation.signs box12112_24_gram617_run0 0 0 2 8 (-117496996729816) false = box12112_24_gram617_left := by decide +kernel

def box12112_24_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram617_run0 0 0 2 8 (-117496996729816) true).map Grid.toRows)
def box12112_24_gram617_right : Option (Grid 12) := box12112_24_gram617_rightRows.map Grid.ofRows
theorem box12112_24_gram617_right_eq : splitChild? row12112Orientation.signs box12112_24_gram617_run0 0 0 2 8 (-117496996729816) true = box12112_24_gram617_right := by decide +kernel

theorem box12112_24_gram618_run : box12112_24_gram617_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram617_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram617_left

def box12112_24_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram617_left 0 0 2 3 (77785585986296) false).map Grid.toRows)
def box12112_24_gram618_left : Option (Grid 12) := box12112_24_gram618_leftRows.map Grid.ofRows
theorem box12112_24_gram618_left_eq : splitChild? row12112Orientation.signs box12112_24_gram617_left 0 0 2 3 (77785585986296) false = box12112_24_gram618_left := by decide +kernel

def box12112_24_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram617_left 0 0 2 3 (77785585986296) true).map Grid.toRows)
def box12112_24_gram618_right : Option (Grid 12) := box12112_24_gram618_rightRows.map Grid.ofRows
theorem box12112_24_gram618_right_eq : splitChild? row12112Orientation.signs box12112_24_gram617_left 0 0 2 3 (77785585986296) true = box12112_24_gram618_right := by decide +kernel

theorem box12112_24_gram619_run : box12112_24_gram618_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram618_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram618_left

def box12112_24_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram618_left 0 0 3 6 (66548568056155) false).map Grid.toRows)
def box12112_24_gram619_left : Option (Grid 12) := box12112_24_gram619_leftRows.map Grid.ofRows
theorem box12112_24_gram619_left_eq : splitChild? row12112Orientation.signs box12112_24_gram618_left 0 0 3 6 (66548568056155) false = box12112_24_gram619_left := by decide +kernel

def box12112_24_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram618_left 0 0 3 6 (66548568056155) true).map Grid.toRows)
def box12112_24_gram619_right : Option (Grid 12) := box12112_24_gram619_rightRows.map Grid.ofRows
theorem box12112_24_gram619_right_eq : splitChild? row12112Orientation.signs box12112_24_gram618_left 0 0 3 6 (66548568056155) true = box12112_24_gram619_right := by decide +kernel

def box12112_24_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram619_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_24_gram620_run0 : Option (Grid 12) := box12112_24_gram620_run0Rows.map Grid.ofRows
theorem box12112_24_gram620_run0_eq : (box12112_24_gram619_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_24_gram620_run0 := by decide +kernel

theorem box12112_24_gram620_run : box12112_24_gram619_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_24_gram620_run0 :=
  box12112_24_gram620_run0_eq

def box12112_24_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_run0 0 0 2 8 (-162951414352495) false).map Grid.toRows)
def box12112_24_gram620_left : Option (Grid 12) := box12112_24_gram620_leftRows.map Grid.ofRows
theorem box12112_24_gram620_left_eq : splitChild? row12112Orientation.signs box12112_24_gram620_run0 0 0 2 8 (-162951414352495) false = box12112_24_gram620_left := by decide +kernel

def box12112_24_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_run0 0 0 2 8 (-162951414352495) true).map Grid.toRows)
def box12112_24_gram620_right : Option (Grid 12) := box12112_24_gram620_rightRows.map Grid.ofRows
theorem box12112_24_gram620_right_eq : splitChild? row12112Orientation.signs box12112_24_gram620_run0 0 0 2 8 (-162951414352495) true = box12112_24_gram620_right := by decide +kernel

theorem box12112_24_gram652_run : box12112_24_gram620_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram620_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram620_right

def box12112_24_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_right 0 0 2 3 (52186873735377) false).map Grid.toRows)
def box12112_24_gram652_left : Option (Grid 12) := box12112_24_gram652_leftRows.map Grid.ofRows
theorem box12112_24_gram652_left_eq : splitChild? row12112Orientation.signs box12112_24_gram620_right 0 0 2 3 (52186873735377) false = box12112_24_gram652_left := by decide +kernel

def box12112_24_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_right 0 0 2 3 (52186873735377) true).map Grid.toRows)
def box12112_24_gram652_right : Option (Grid 12) := box12112_24_gram652_rightRows.map Grid.ofRows
theorem box12112_24_gram652_right_eq : splitChild? row12112Orientation.signs box12112_24_gram620_right 0 0 2 3 (52186873735377) true = box12112_24_gram652_right := by decide +kernel

def box12112_24_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram652_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_24_gram653_run0 : Option (Grid 12) := box12112_24_gram653_run0Rows.map Grid.ofRows
theorem box12112_24_gram653_run0_eq : (box12112_24_gram652_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram653_run0 := by decide +kernel

theorem box12112_24_gram653_run : box12112_24_gram652_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram653_run0 :=
  box12112_24_gram653_run0_eq

def box12112_24_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram653_run0 0 0 3 6 (42905690736319) false).map Grid.toRows)
def box12112_24_gram653_left : Option (Grid 12) := box12112_24_gram653_leftRows.map Grid.ofRows
theorem box12112_24_gram653_left_eq : splitChild? row12112Orientation.signs box12112_24_gram653_run0 0 0 3 6 (42905690736319) false = box12112_24_gram653_left := by decide +kernel

def box12112_24_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram653_run0 0 0 3 6 (42905690736319) true).map Grid.toRows)
def box12112_24_gram653_right : Option (Grid 12) := box12112_24_gram653_rightRows.map Grid.ofRows
theorem box12112_24_gram653_right_eq : splitChild? row12112Orientation.signs box12112_24_gram653_run0 0 0 3 6 (42905690736319) true = box12112_24_gram653_right := by decide +kernel

def box12112_24_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram652_right.bind (run row12112Orientation.signs 3 0x728342532130))).map Grid.toRows)
def box12112_24_gram714_run0 : Option (Grid 12) := box12112_24_gram714_run0Rows.map Grid.ofRows
theorem box12112_24_gram714_run0_eq : (box12112_24_gram652_right.bind (run row12112Orientation.signs 3 0x728342532130)) = box12112_24_gram714_run0 := by decide +kernel

theorem box12112_24_gram714_run : box12112_24_gram652_right.bind (run row12112Orientation.signs 3 0x728342532130) = box12112_24_gram714_run0 :=
  box12112_24_gram714_run0_eq

def box12112_24_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram714_run0 0 0 3 6 (42905690736319) false).map Grid.toRows)
def box12112_24_gram714_left : Option (Grid 12) := box12112_24_gram714_leftRows.map Grid.ofRows
theorem box12112_24_gram714_left_eq : splitChild? row12112Orientation.signs box12112_24_gram714_run0 0 0 3 6 (42905690736319) false = box12112_24_gram714_left := by decide +kernel

def box12112_24_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram714_run0 0 0 3 6 (42905690736319) true).map Grid.toRows)
def box12112_24_gram714_right : Option (Grid 12) := box12112_24_gram714_rightRows.map Grid.ofRows
theorem box12112_24_gram714_right_eq : splitChild? row12112Orientation.signs box12112_24_gram714_run0 0 0 3 6 (42905690736319) true = box12112_24_gram714_right := by decide +kernel

def box12112_24_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram619_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_24_gram777_run0 : Option (Grid 12) := box12112_24_gram777_run0Rows.map Grid.ofRows
theorem box12112_24_gram777_run0_eq : (box12112_24_gram619_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_24_gram777_run0 := by decide +kernel

theorem box12112_24_gram777_run : box12112_24_gram619_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_24_gram777_run0 :=
  box12112_24_gram777_run0_eq

def box12112_24_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram777_run0 0 0 2 8 (-162951414352495) false).map Grid.toRows)
def box12112_24_gram777_left : Option (Grid 12) := box12112_24_gram777_leftRows.map Grid.ofRows
theorem box12112_24_gram777_left_eq : splitChild? row12112Orientation.signs box12112_24_gram777_run0 0 0 2 8 (-162951414352495) false = box12112_24_gram777_left := by decide +kernel

def box12112_24_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram777_run0 0 0 2 8 (-162951414352495) true).map Grid.toRows)
def box12112_24_gram777_right : Option (Grid 12) := box12112_24_gram777_rightRows.map Grid.ofRows
theorem box12112_24_gram777_right_eq : splitChild? row12112Orientation.signs box12112_24_gram777_run0 0 0 2 8 (-162951414352495) true = box12112_24_gram777_right := by decide +kernel

def box12112_24_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram777_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_24_gram799_run0 : Option (Grid 12) := box12112_24_gram799_run0Rows.map Grid.ofRows
theorem box12112_24_gram799_run0_eq : (box12112_24_gram777_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_24_gram799_run0 := by decide +kernel

theorem box12112_24_gram799_run : box12112_24_gram777_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_24_gram799_run0 :=
  box12112_24_gram799_run0_eq

def box12112_24_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram799_run0 0 0 2 3 (52186873735377) false).map Grid.toRows)
def box12112_24_gram799_left : Option (Grid 12) := box12112_24_gram799_leftRows.map Grid.ofRows
theorem box12112_24_gram799_left_eq : splitChild? row12112Orientation.signs box12112_24_gram799_run0 0 0 2 3 (52186873735377) false = box12112_24_gram799_left := by decide +kernel

def box12112_24_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram799_run0 0 0 2 3 (52186873735377) true).map Grid.toRows)
def box12112_24_gram799_right : Option (Grid 12) := box12112_24_gram799_rightRows.map Grid.ofRows
theorem box12112_24_gram799_right_eq : splitChild? row12112Orientation.signs box12112_24_gram799_run0 0 0 2 3 (52186873735377) true = box12112_24_gram799_right := by decide +kernel

def box12112_24_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram799_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_24_gram809_run0 : Option (Grid 12) := box12112_24_gram809_run0Rows.map Grid.ofRows
theorem box12112_24_gram809_run0_eq : (box12112_24_gram799_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram809_run0 := by decide +kernel

theorem box12112_24_gram809_run : box12112_24_gram799_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram809_run0 :=
  box12112_24_gram809_run0_eq

def box12112_24_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram809_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
def box12112_24_gram809_left : Option (Grid 12) := box12112_24_gram809_leftRows.map Grid.ofRows
theorem box12112_24_gram809_left_eq : splitChild? row12112Orientation.signs box12112_24_gram809_run0 0 0 3 6 (90191445375991) false = box12112_24_gram809_left := by decide +kernel

def box12112_24_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram809_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
def box12112_24_gram809_right : Option (Grid 12) := box12112_24_gram809_rightRows.map Grid.ofRows
theorem box12112_24_gram809_right_eq : splitChild? row12112Orientation.signs box12112_24_gram809_run0 0 0 3 6 (90191445375991) true = box12112_24_gram809_right := by decide +kernel

def box12112_24_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram617_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_24_gram879_run0 : Option (Grid 12) := box12112_24_gram879_run0Rows.map Grid.ofRows
theorem box12112_24_gram879_run0_eq : (box12112_24_gram617_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram879_run0 := by decide +kernel

theorem box12112_24_gram879_run : box12112_24_gram617_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram879_run0 :=
  box12112_24_gram879_run0_eq

def box12112_24_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram879_run0 0 0 2 3 (90548682865285) false).map Grid.toRows)
def box12112_24_gram879_left : Option (Grid 12) := box12112_24_gram879_leftRows.map Grid.ofRows
theorem box12112_24_gram879_left_eq : splitChild? row12112Orientation.signs box12112_24_gram879_run0 0 0 2 3 (90548682865285) false = box12112_24_gram879_left := by decide +kernel

def box12112_24_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram879_run0 0 0 2 3 (90548682865285) true).map Grid.toRows)
def box12112_24_gram879_right : Option (Grid 12) := box12112_24_gram879_rightRows.map Grid.ofRows
theorem box12112_24_gram879_right_eq : splitChild? row12112Orientation.signs box12112_24_gram879_run0 0 0 2 3 (90548682865285) true = box12112_24_gram879_right := by decide +kernel

theorem box12112_24_gram880_run : box12112_24_gram879_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram879_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram879_left

def box12112_24_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram879_left 0 0 3 6 (66548568056155) false).map Grid.toRows)
def box12112_24_gram880_left : Option (Grid 12) := box12112_24_gram880_leftRows.map Grid.ofRows
theorem box12112_24_gram880_left_eq : splitChild? row12112Orientation.signs box12112_24_gram879_left 0 0 3 6 (66548568056155) false = box12112_24_gram880_left := by decide +kernel

def box12112_24_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram879_left 0 0 3 6 (66548568056155) true).map Grid.toRows)
def box12112_24_gram880_right : Option (Grid 12) := box12112_24_gram880_rightRows.map Grid.ofRows
theorem box12112_24_gram880_right_eq : splitChild? row12112Orientation.signs box12112_24_gram879_left 0 0 3 6 (66548568056155) true = box12112_24_gram880_right := by decide +kernel

def box12112_24_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram880_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_24_gram881_run0 : Option (Grid 12) := box12112_24_gram881_run0Rows.map Grid.ofRows
theorem box12112_24_gram881_run0_eq : (box12112_24_gram880_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_24_gram881_run0 := by decide +kernel

theorem box12112_24_gram881_run : box12112_24_gram880_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_24_gram881_run0 :=
  box12112_24_gram881_run0_eq

def box12112_24_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram881_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
def box12112_24_gram881_left : Option (Grid 12) := box12112_24_gram881_leftRows.map Grid.ofRows
theorem box12112_24_gram881_left_eq : splitChild? row12112Orientation.signs box12112_24_gram881_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram881_left := by decide +kernel

def box12112_24_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram881_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
def box12112_24_gram881_right : Option (Grid 12) := box12112_24_gram881_rightRows.map Grid.ofRows
theorem box12112_24_gram881_right_eq : splitChild? row12112Orientation.signs box12112_24_gram881_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram881_right := by decide +kernel

theorem box12112_24_gram882_run : box12112_24_gram881_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram881_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram881_left

def box12112_24_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram881_left 0 0 2 3 (58568422174871) false).map Grid.toRows)
def box12112_24_gram882_left : Option (Grid 12) := box12112_24_gram882_leftRows.map Grid.ofRows
theorem box12112_24_gram882_left_eq : splitChild? row12112Orientation.signs box12112_24_gram881_left 0 0 2 3 (58568422174871) false = box12112_24_gram882_left := by decide +kernel

def box12112_24_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram881_left 0 0 2 3 (58568422174871) true).map Grid.toRows)
def box12112_24_gram882_right : Option (Grid 12) := box12112_24_gram882_rightRows.map Grid.ofRows
theorem box12112_24_gram882_right_eq : splitChild? row12112Orientation.signs box12112_24_gram881_left 0 0 2 3 (58568422174871) true = box12112_24_gram882_right := by decide +kernel

theorem box12112_24_gram886_run : box12112_24_gram882_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram882_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram882_right

def box12112_24_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram882_right 0 0 3 6 (42905690736319) false).map Grid.toRows)
def box12112_24_gram886_left : Option (Grid 12) := box12112_24_gram886_leftRows.map Grid.ofRows
theorem box12112_24_gram886_left_eq : splitChild? row12112Orientation.signs box12112_24_gram882_right 0 0 3 6 (42905690736319) false = box12112_24_gram886_left := by decide +kernel

def box12112_24_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram882_right 0 0 3 6 (42905690736319) true).map Grid.toRows)
def box12112_24_gram886_right : Option (Grid 12) := box12112_24_gram886_rightRows.map Grid.ofRows
theorem box12112_24_gram886_right_eq : splitChild? row12112Orientation.signs box12112_24_gram882_right 0 0 3 6 (42905690736319) true = box12112_24_gram886_right := by decide +kernel

theorem box12112_24_gram1040_run : box12112_24_gram616_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram616_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram616_right

def box12112_24_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram616_right 0 0 2 8 (-117496996729816) false).map Grid.toRows)
def box12112_24_gram1040_left : Option (Grid 12) := box12112_24_gram1040_leftRows.map Grid.ofRows
theorem box12112_24_gram1040_left_eq : splitChild? row12112Orientation.signs box12112_24_gram616_right 0 0 2 8 (-117496996729816) false = box12112_24_gram1040_left := by decide +kernel

def box12112_24_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram616_right 0 0 2 8 (-117496996729816) true).map Grid.toRows)
def box12112_24_gram1040_right : Option (Grid 12) := box12112_24_gram1040_rightRows.map Grid.ofRows
theorem box12112_24_gram1040_right_eq : splitChild? row12112Orientation.signs box12112_24_gram616_right 0 0 2 8 (-117496996729816) true = box12112_24_gram1040_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
