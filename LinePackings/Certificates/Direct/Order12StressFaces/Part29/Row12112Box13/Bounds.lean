module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206189216533576, 206373934487043)))).map Grid.toRows)
def box12112_13_start : Option (Grid 12) := box12112_13_startRows.map Grid.ofRows
theorem box12112_13_start_eq : (some (angleStart row12112Pattern row12112Cuts (206189216533576, 206373934487043))) = box12112_13_start := by decide +kernel

def box12112_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_13_gram0_run0 : Option (Grid 12) := box12112_13_gram0_run0Rows.map Grid.ofRows
theorem box12112_13_gram0_run0_eq : (box12112_13_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_13_gram0_run0 := by decide +kernel

theorem box12112_13_gram0_run : box12112_13_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_13_gram0_run0 :=
  box12112_13_gram0_run0_eq

def box12112_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_run0 0 0 3 6 (14696021708163) false).map Grid.toRows)
def box12112_13_gram0_left : Option (Grid 12) := box12112_13_gram0_leftRows.map Grid.ofRows
theorem box12112_13_gram0_left_eq : splitChild? row12112Orientation.signs box12112_13_gram0_run0 0 0 3 6 (14696021708163) false = box12112_13_gram0_left := by decide +kernel

def box12112_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_run0 0 0 3 6 (14696021708163) true).map Grid.toRows)
def box12112_13_gram0_right : Option (Grid 12) := box12112_13_gram0_rightRows.map Grid.ofRows
theorem box12112_13_gram0_right_eq : splitChild? row12112Orientation.signs box12112_13_gram0_run0 0 0 3 6 (14696021708163) true = box12112_13_gram0_right := by decide +kernel

theorem box12112_13_gram1_run : box12112_13_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram0_left

def box12112_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_left 0 0 3 6 (-81142934681277) false).map Grid.toRows)
def box12112_13_gram1_left : Option (Grid 12) := box12112_13_gram1_leftRows.map Grid.ofRows
theorem box12112_13_gram1_left_eq : splitChild? row12112Orientation.signs box12112_13_gram0_left 0 0 3 6 (-81142934681277) false = box12112_13_gram1_left := by decide +kernel

def box12112_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_left 0 0 3 6 (-81142934681277) true).map Grid.toRows)
def box12112_13_gram1_right : Option (Grid 12) := box12112_13_gram1_rightRows.map Grid.ofRows
theorem box12112_13_gram1_right_eq : splitChild? row12112Orientation.signs box12112_13_gram0_left 0 0 3 6 (-81142934681277) true = box12112_13_gram1_right := by decide +kernel

theorem box12112_13_gram61_run : box12112_13_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram1_right

def box12112_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram1_right 0 0 2 8 (-113489523412053) false).map Grid.toRows)
def box12112_13_gram61_left : Option (Grid 12) := box12112_13_gram61_leftRows.map Grid.ofRows
theorem box12112_13_gram61_left_eq : splitChild? row12112Orientation.signs box12112_13_gram1_right 0 0 2 8 (-113489523412053) false = box12112_13_gram61_left := by decide +kernel

def box12112_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram1_right 0 0 2 8 (-113489523412053) true).map Grid.toRows)
def box12112_13_gram61_right : Option (Grid 12) := box12112_13_gram61_rightRows.map Grid.ofRows
theorem box12112_13_gram61_right_eq : splitChild? row12112Orientation.signs box12112_13_gram1_right 0 0 2 8 (-113489523412053) true = box12112_13_gram61_right := by decide +kernel

def box12112_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram61_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_13_gram62_run0 : Option (Grid 12) := box12112_13_gram62_run0Rows.map Grid.ofRows
theorem box12112_13_gram62_run0_eq : (box12112_13_gram61_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_13_gram62_run0 := by decide +kernel

theorem box12112_13_gram62_run : box12112_13_gram61_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_13_gram62_run0 :=
  box12112_13_gram62_run0_eq

def box12112_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram62_run0 0 0 2 3 (77687806306622) false).map Grid.toRows)
def box12112_13_gram62_left : Option (Grid 12) := box12112_13_gram62_leftRows.map Grid.ofRows
theorem box12112_13_gram62_left_eq : splitChild? row12112Orientation.signs box12112_13_gram62_run0 0 0 2 3 (77687806306622) false = box12112_13_gram62_left := by decide +kernel

def box12112_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram62_run0 0 0 2 3 (77687806306622) true).map Grid.toRows)
def box12112_13_gram62_right : Option (Grid 12) := box12112_13_gram62_rightRows.map Grid.ofRows
theorem box12112_13_gram62_right_eq : splitChild? row12112Orientation.signs box12112_13_gram62_run0 0 0 2 3 (77687806306622) true = box12112_13_gram62_right := by decide +kernel

def box12112_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram62_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_13_gram63_run0 : Option (Grid 12) := box12112_13_gram63_run0Rows.map Grid.ofRows
theorem box12112_13_gram63_run0_eq : (box12112_13_gram62_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_13_gram63_run0 := by decide +kernel

theorem box12112_13_gram63_run : box12112_13_gram62_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_13_gram63_run0 :=
  box12112_13_gram63_run0_eq

def box12112_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram63_run0 0 0 3 6 (-33223456486557) false).map Grid.toRows)
def box12112_13_gram63_left : Option (Grid 12) := box12112_13_gram63_leftRows.map Grid.ofRows
theorem box12112_13_gram63_left_eq : splitChild? row12112Orientation.signs box12112_13_gram63_run0 0 0 3 6 (-33223456486557) false = box12112_13_gram63_left := by decide +kernel

def box12112_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram63_run0 0 0 3 6 (-33223456486557) true).map Grid.toRows)
def box12112_13_gram63_right : Option (Grid 12) := box12112_13_gram63_rightRows.map Grid.ofRows
theorem box12112_13_gram63_right_eq : splitChild? row12112Orientation.signs box12112_13_gram63_run0 0 0 3 6 (-33223456486557) true = box12112_13_gram63_right := by decide +kernel

def box12112_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram63_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_13_gram131_run0 : Option (Grid 12) := box12112_13_gram131_run0Rows.map Grid.ofRows
theorem box12112_13_gram131_run0_eq : (box12112_13_gram63_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_13_gram131_run0 := by decide +kernel

theorem box12112_13_gram131_run : box12112_13_gram63_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_13_gram131_run0 :=
  box12112_13_gram131_run0_eq

def box12112_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_run0 0 0 2 8 (-159931728949548) false).map Grid.toRows)
def box12112_13_gram131_left : Option (Grid 12) := box12112_13_gram131_leftRows.map Grid.ofRows
theorem box12112_13_gram131_left_eq : splitChild? row12112Orientation.signs box12112_13_gram131_run0 0 0 2 8 (-159931728949548) false = box12112_13_gram131_left := by decide +kernel

def box12112_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_run0 0 0 2 8 (-159931728949548) true).map Grid.toRows)
def box12112_13_gram131_right : Option (Grid 12) := box12112_13_gram131_rightRows.map Grid.ofRows
theorem box12112_13_gram131_right_eq : splitChild? row12112Orientation.signs box12112_13_gram131_run0 0 0 2 8 (-159931728949548) true = box12112_13_gram131_right := by decide +kernel

theorem box12112_13_gram165_run : box12112_13_gram131_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram131_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram131_right

def box12112_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_right 0 0 2 3 (49146459321842) false).map Grid.toRows)
def box12112_13_gram165_left : Option (Grid 12) := box12112_13_gram165_leftRows.map Grid.ofRows
theorem box12112_13_gram165_left_eq : splitChild? row12112Orientation.signs box12112_13_gram131_right 0 0 2 3 (49146459321842) false = box12112_13_gram165_left := by decide +kernel

def box12112_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_right 0 0 2 3 (49146459321842) true).map Grid.toRows)
def box12112_13_gram165_right : Option (Grid 12) := box12112_13_gram165_rightRows.map Grid.ofRows
theorem box12112_13_gram165_right_eq : splitChild? row12112Orientation.signs box12112_13_gram131_right 0 0 2 3 (49146459321842) true = box12112_13_gram165_right := by decide +kernel

def box12112_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram165_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_13_gram166_run0 : Option (Grid 12) := box12112_13_gram166_run0Rows.map Grid.ofRows
theorem box12112_13_gram166_run0_eq : (box12112_13_gram165_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_13_gram166_run0 := by decide +kernel

theorem box12112_13_gram166_run : box12112_13_gram165_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_13_gram166_run0 :=
  box12112_13_gram166_run0_eq

def box12112_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram166_run0 0 0 3 6 (-9263717389197) false).map Grid.toRows)
def box12112_13_gram166_left : Option (Grid 12) := box12112_13_gram166_leftRows.map Grid.ofRows
theorem box12112_13_gram166_left_eq : splitChild? row12112Orientation.signs box12112_13_gram166_run0 0 0 3 6 (-9263717389197) false = box12112_13_gram166_left := by decide +kernel

def box12112_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram166_run0 0 0 3 6 (-9263717389197) true).map Grid.toRows)
def box12112_13_gram166_right : Option (Grid 12) := box12112_13_gram166_rightRows.map Grid.ofRows
theorem box12112_13_gram166_right_eq : splitChild? row12112Orientation.signs box12112_13_gram166_run0 0 0 3 6 (-9263717389197) true = box12112_13_gram166_right := by decide +kernel

theorem box12112_13_gram243_run : box12112_13_gram61_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram61_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram61_right

def box12112_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram61_right 0 0 2 3 (85890199139742) false).map Grid.toRows)
def box12112_13_gram243_left : Option (Grid 12) := box12112_13_gram243_leftRows.map Grid.ofRows
theorem box12112_13_gram243_left_eq : splitChild? row12112Orientation.signs box12112_13_gram61_right 0 0 2 3 (85890199139742) false = box12112_13_gram243_left := by decide +kernel

def box12112_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram61_right 0 0 2 3 (85890199139742) true).map Grid.toRows)
def box12112_13_gram243_right : Option (Grid 12) := box12112_13_gram243_rightRows.map Grid.ofRows
theorem box12112_13_gram243_right_eq : splitChild? row12112Orientation.signs box12112_13_gram61_right 0 0 2 3 (85890199139742) true = box12112_13_gram243_right := by decide +kernel

def box12112_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram243_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_13_gram244_run0 : Option (Grid 12) := box12112_13_gram244_run0Rows.map Grid.ofRows
theorem box12112_13_gram244_run0_eq : (box12112_13_gram243_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_13_gram244_run0 := by decide +kernel

theorem box12112_13_gram244_run : box12112_13_gram243_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_13_gram244_run0 :=
  box12112_13_gram244_run0_eq

def box12112_13_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram244_run0 0 0 3 6 (-33223456486557) false).map Grid.toRows)
def box12112_13_gram244_left : Option (Grid 12) := box12112_13_gram244_leftRows.map Grid.ofRows
theorem box12112_13_gram244_left_eq : splitChild? row12112Orientation.signs box12112_13_gram244_run0 0 0 3 6 (-33223456486557) false = box12112_13_gram244_left := by decide +kernel

def box12112_13_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram244_run0 0 0 3 6 (-33223456486557) true).map Grid.toRows)
def box12112_13_gram244_right : Option (Grid 12) := box12112_13_gram244_rightRows.map Grid.ofRows
theorem box12112_13_gram244_right_eq : splitChild? row12112Orientation.signs box12112_13_gram244_run0 0 0 3 6 (-33223456486557) true = box12112_13_gram244_right := by decide +kernel

def box12112_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram244_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_13_gram296_run0 : Option (Grid 12) := box12112_13_gram296_run0Rows.map Grid.ofRows
theorem box12112_13_gram296_run0_eq : (box12112_13_gram244_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_13_gram296_run0 := by decide +kernel

theorem box12112_13_gram296_run : box12112_13_gram244_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_13_gram296_run0 :=
  box12112_13_gram296_run0_eq

def box12112_13_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram296_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
def box12112_13_gram296_left : Option (Grid 12) := box12112_13_gram296_leftRows.map Grid.ofRows
theorem box12112_13_gram296_left_eq : splitChild? row12112Orientation.signs box12112_13_gram296_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram296_left := by decide +kernel

def box12112_13_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram296_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
def box12112_13_gram296_right : Option (Grid 12) := box12112_13_gram296_rightRows.map Grid.ofRows
theorem box12112_13_gram296_right_eq : splitChild? row12112Orientation.signs box12112_13_gram296_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram296_right := by decide +kernel

theorem box12112_13_gram297_run : box12112_13_gram296_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram296_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram296_left

def box12112_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram296_left 0 0 2 3 (53247655738402) false).map Grid.toRows)
def box12112_13_gram297_left : Option (Grid 12) := box12112_13_gram297_leftRows.map Grid.ofRows
theorem box12112_13_gram297_left_eq : splitChild? row12112Orientation.signs box12112_13_gram296_left 0 0 2 3 (53247655738402) false = box12112_13_gram297_left := by decide +kernel

def box12112_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram296_left 0 0 2 3 (53247655738402) true).map Grid.toRows)
def box12112_13_gram297_right : Option (Grid 12) := box12112_13_gram297_rightRows.map Grid.ofRows
theorem box12112_13_gram297_right_eq : splitChild? row12112Orientation.signs box12112_13_gram296_left 0 0 2 3 (53247655738402) true = box12112_13_gram297_right := by decide +kernel

theorem box12112_13_gram372_run : box12112_13_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram0_right

def box12112_13_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_right 0 0 3 6 (110534978097603) false).map Grid.toRows)
def box12112_13_gram372_left : Option (Grid 12) := box12112_13_gram372_leftRows.map Grid.ofRows
theorem box12112_13_gram372_left_eq : splitChild? row12112Orientation.signs box12112_13_gram0_right 0 0 3 6 (110534978097603) false = box12112_13_gram372_left := by decide +kernel

def box12112_13_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram0_right 0 0 3 6 (110534978097603) true).map Grid.toRows)
def box12112_13_gram372_right : Option (Grid 12) := box12112_13_gram372_rightRows.map Grid.ofRows
theorem box12112_13_gram372_right_eq : splitChild? row12112Orientation.signs box12112_13_gram0_right 0 0 3 6 (110534978097603) true = box12112_13_gram372_right := by decide +kernel

theorem box12112_13_gram373_run : box12112_13_gram372_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram372_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram372_left

def box12112_13_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram372_left 0 0 2 8 (-113489523412053) false).map Grid.toRows)
def box12112_13_gram373_left : Option (Grid 12) := box12112_13_gram373_leftRows.map Grid.ofRows
theorem box12112_13_gram373_left_eq : splitChild? row12112Orientation.signs box12112_13_gram372_left 0 0 2 8 (-113489523412053) false = box12112_13_gram373_left := by decide +kernel

def box12112_13_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram372_left 0 0 2 8 (-113489523412053) true).map Grid.toRows)
def box12112_13_gram373_right : Option (Grid 12) := box12112_13_gram373_rightRows.map Grid.ofRows
theorem box12112_13_gram373_right_eq : splitChild? row12112Orientation.signs box12112_13_gram372_left 0 0 2 8 (-113489523412053) true = box12112_13_gram373_right := by decide +kernel

def box12112_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram373_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_13_gram374_run0 : Option (Grid 12) := box12112_13_gram374_run0Rows.map Grid.ofRows
theorem box12112_13_gram374_run0_eq : (box12112_13_gram373_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_13_gram374_run0 := by decide +kernel

theorem box12112_13_gram374_run : box12112_13_gram373_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_13_gram374_run0 :=
  box12112_13_gram374_run0_eq

def box12112_13_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram374_run0 0 0 2 3 (77687806306622) false).map Grid.toRows)
def box12112_13_gram374_left : Option (Grid 12) := box12112_13_gram374_leftRows.map Grid.ofRows
theorem box12112_13_gram374_left_eq : splitChild? row12112Orientation.signs box12112_13_gram374_run0 0 0 2 3 (77687806306622) false = box12112_13_gram374_left := by decide +kernel

def box12112_13_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram374_run0 0 0 2 3 (77687806306622) true).map Grid.toRows)
def box12112_13_gram374_right : Option (Grid 12) := box12112_13_gram374_rightRows.map Grid.ofRows
theorem box12112_13_gram374_right_eq : splitChild? row12112Orientation.signs box12112_13_gram374_run0 0 0 2 3 (77687806306622) true = box12112_13_gram374_right := by decide +kernel

theorem box12112_13_gram375_run : box12112_13_gram374_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram374_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram374_left

def box12112_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram374_left 0 0 3 6 (62615499902883) false).map Grid.toRows)
def box12112_13_gram375_left : Option (Grid 12) := box12112_13_gram375_leftRows.map Grid.ofRows
theorem box12112_13_gram375_left_eq : splitChild? row12112Orientation.signs box12112_13_gram374_left 0 0 3 6 (62615499902883) false = box12112_13_gram375_left := by decide +kernel

def box12112_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram374_left 0 0 3 6 (62615499902883) true).map Grid.toRows)
def box12112_13_gram375_right : Option (Grid 12) := box12112_13_gram375_rightRows.map Grid.ofRows
theorem box12112_13_gram375_right_eq : splitChild? row12112Orientation.signs box12112_13_gram374_left 0 0 3 6 (62615499902883) true = box12112_13_gram375_right := by decide +kernel

def box12112_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram375_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_13_gram376_run0 : Option (Grid 12) := box12112_13_gram376_run0Rows.map Grid.ofRows
theorem box12112_13_gram376_run0_eq : (box12112_13_gram375_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_13_gram376_run0 := by decide +kernel

theorem box12112_13_gram376_run : box12112_13_gram375_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_13_gram376_run0 :=
  box12112_13_gram376_run0_eq

def box12112_13_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram376_run0 0 0 2 8 (-159931728949548) false).map Grid.toRows)
def box12112_13_gram376_left : Option (Grid 12) := box12112_13_gram376_leftRows.map Grid.ofRows
theorem box12112_13_gram376_left_eq : splitChild? row12112Orientation.signs box12112_13_gram376_run0 0 0 2 8 (-159931728949548) false = box12112_13_gram376_left := by decide +kernel

def box12112_13_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram376_run0 0 0 2 8 (-159931728949548) true).map Grid.toRows)
def box12112_13_gram376_right : Option (Grid 12) := box12112_13_gram376_rightRows.map Grid.ofRows
theorem box12112_13_gram376_right_eq : splitChild? row12112Orientation.signs box12112_13_gram376_run0 0 0 2 8 (-159931728949548) true = box12112_13_gram376_right := by decide +kernel

theorem box12112_13_gram400_run : box12112_13_gram376_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram376_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram376_right

def box12112_13_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram376_right 0 0 2 3 (49146459321842) false).map Grid.toRows)
def box12112_13_gram400_left : Option (Grid 12) := box12112_13_gram400_leftRows.map Grid.ofRows
theorem box12112_13_gram400_left_eq : splitChild? row12112Orientation.signs box12112_13_gram376_right 0 0 2 3 (49146459321842) false = box12112_13_gram400_left := by decide +kernel

def box12112_13_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram376_right 0 0 2 3 (49146459321842) true).map Grid.toRows)
def box12112_13_gram400_right : Option (Grid 12) := box12112_13_gram400_rightRows.map Grid.ofRows
theorem box12112_13_gram400_right_eq : splitChild? row12112Orientation.signs box12112_13_gram376_right 0 0 2 3 (49146459321842) true = box12112_13_gram400_right := by decide +kernel

def box12112_13_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram375_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_13_gram461_run0 : Option (Grid 12) := box12112_13_gram461_run0Rows.map Grid.ofRows
theorem box12112_13_gram461_run0_eq : (box12112_13_gram375_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_13_gram461_run0 := by decide +kernel

theorem box12112_13_gram461_run : box12112_13_gram375_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_13_gram461_run0 :=
  box12112_13_gram461_run0_eq

def box12112_13_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram461_run0 0 0 2 8 (-159931728949548) false).map Grid.toRows)
def box12112_13_gram461_left : Option (Grid 12) := box12112_13_gram461_leftRows.map Grid.ofRows
theorem box12112_13_gram461_left_eq : splitChild? row12112Orientation.signs box12112_13_gram461_run0 0 0 2 8 (-159931728949548) false = box12112_13_gram461_left := by decide +kernel

def box12112_13_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram461_run0 0 0 2 8 (-159931728949548) true).map Grid.toRows)
def box12112_13_gram461_right : Option (Grid 12) := box12112_13_gram461_rightRows.map Grid.ofRows
theorem box12112_13_gram461_right_eq : splitChild? row12112Orientation.signs box12112_13_gram461_run0 0 0 2 8 (-159931728949548) true = box12112_13_gram461_right := by decide +kernel

def box12112_13_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram373_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_13_gram517_run0 : Option (Grid 12) := box12112_13_gram517_run0Rows.map Grid.ofRows
theorem box12112_13_gram517_run0_eq : (box12112_13_gram373_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_13_gram517_run0 := by decide +kernel

theorem box12112_13_gram517_run : box12112_13_gram373_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_13_gram517_run0 :=
  box12112_13_gram517_run0_eq

def box12112_13_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram517_run0 0 0 2 3 (86058053316122) false).map Grid.toRows)
def box12112_13_gram517_left : Option (Grid 12) := box12112_13_gram517_leftRows.map Grid.ofRows
theorem box12112_13_gram517_left_eq : splitChild? row12112Orientation.signs box12112_13_gram517_run0 0 0 2 3 (86058053316122) false = box12112_13_gram517_left := by decide +kernel

def box12112_13_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram517_run0 0 0 2 3 (86058053316122) true).map Grid.toRows)
def box12112_13_gram517_right : Option (Grid 12) := box12112_13_gram517_rightRows.map Grid.ofRows
theorem box12112_13_gram517_right_eq : splitChild? row12112Orientation.signs box12112_13_gram517_run0 0 0 2 3 (86058053316122) true = box12112_13_gram517_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
