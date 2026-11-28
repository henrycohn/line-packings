module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12133_12_start : Option (Grid 12) := box12133_12_startRows.map Grid.ofRows
theorem box12133_12_start_eq : (some (angleStart row12133Pattern row12133Cuts (208221114021707, 208590549928640))) = box12133_12_start := by decide +kernel

def box12133_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b987b3b083b173))).map Grid.toRows)
def box12133_12_gram0_run0 : Option (Grid 12) := box12133_12_gram0_run0Rows.map Grid.ofRows
theorem box12133_12_gram0_run0_eq : (box12133_12_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b987b3b083b173)) = box12133_12_gram0_run0 := by decide +kernel

theorem box12133_12_gram0_run : box12133_12_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b987b3b083b173) = box12133_12_gram0_run0 :=
  box12133_12_gram0_run0_eq

def box12133_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram0_run0 0 0 1 10 (117589355706549) false).map Grid.toRows)
def box12133_12_gram0_left : Option (Grid 12) := box12133_12_gram0_leftRows.map Grid.ofRows
theorem box12133_12_gram0_left_eq : splitChild? row12133Orientation.signs box12133_12_gram0_run0 0 0 1 10 (117589355706549) false = box12133_12_gram0_left := by decide +kernel

def box12133_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram0_run0 0 0 1 10 (117589355706549) true).map Grid.toRows)
def box12133_12_gram0_right : Option (Grid 12) := box12133_12_gram0_rightRows.map Grid.ofRows
theorem box12133_12_gram0_right_eq : splitChild? row12133Orientation.signs box12133_12_gram0_run0 0 0 1 10 (117589355706549) true = box12133_12_gram0_right := by decide +kernel

theorem box12133_12_gram1_run : box12133_12_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram0_left

def box12133_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram0_left 0 0 1 8 (119621583717204) false).map Grid.toRows)
def box12133_12_gram1_left : Option (Grid 12) := box12133_12_gram1_leftRows.map Grid.ofRows
theorem box12133_12_gram1_left_eq : splitChild? row12133Orientation.signs box12133_12_gram0_left 0 0 1 8 (119621583717204) false = box12133_12_gram1_left := by decide +kernel

def box12133_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram0_left 0 0 1 8 (119621583717204) true).map Grid.toRows)
def box12133_12_gram1_right : Option (Grid 12) := box12133_12_gram1_rightRows.map Grid.ofRows
theorem box12133_12_gram1_right_eq : splitChild? row12133Orientation.signs box12133_12_gram0_left 0 0 1 8 (119621583717204) true = box12133_12_gram1_right := by decide +kernel

theorem box12133_12_gram2_run : box12133_12_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram1_left

def box12133_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram1_left 0 0 4 8 (102312193020560) false).map Grid.toRows)
def box12133_12_gram2_left : Option (Grid 12) := box12133_12_gram2_leftRows.map Grid.ofRows
theorem box12133_12_gram2_left_eq : splitChild? row12133Orientation.signs box12133_12_gram1_left 0 0 4 8 (102312193020560) false = box12133_12_gram2_left := by decide +kernel

def box12133_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram1_left 0 0 4 8 (102312193020560) true).map Grid.toRows)
def box12133_12_gram2_right : Option (Grid 12) := box12133_12_gram2_rightRows.map Grid.ofRows
theorem box12133_12_gram2_right_eq : splitChild? row12133Orientation.signs box12133_12_gram1_left 0 0 4 8 (102312193020560) true = box12133_12_gram2_right := by decide +kernel

def box12133_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_12_gram3_run0 : Option (Grid 12) := box12133_12_gram3_run0Rows.map Grid.ofRows
theorem box12133_12_gram3_run0_eq : (box12133_12_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_12_gram3_run0 := by decide +kernel

theorem box12133_12_gram3_run : box12133_12_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_12_gram3_run0 :=
  box12133_12_gram3_run0_eq

def box12133_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram3_run0 0 0 1 10 (72088758595503) false).map Grid.toRows)
def box12133_12_gram3_left : Option (Grid 12) := box12133_12_gram3_leftRows.map Grid.ofRows
theorem box12133_12_gram3_left_eq : splitChild? row12133Orientation.signs box12133_12_gram3_run0 0 0 1 10 (72088758595503) false = box12133_12_gram3_left := by decide +kernel

def box12133_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram3_run0 0 0 1 10 (72088758595503) true).map Grid.toRows)
def box12133_12_gram3_right : Option (Grid 12) := box12133_12_gram3_rightRows.map Grid.ofRows
theorem box12133_12_gram3_right_eq : splitChild? row12133Orientation.signs box12133_12_gram3_run0 0 0 1 10 (72088758595503) true = box12133_12_gram3_right := by decide +kernel

theorem box12133_12_gram29_run : box12133_12_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram3_right

def box12133_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram3_right 0 0 1 8 (75137100611486) false).map Grid.toRows)
def box12133_12_gram29_left : Option (Grid 12) := box12133_12_gram29_leftRows.map Grid.ofRows
theorem box12133_12_gram29_left_eq : splitChild? row12133Orientation.signs box12133_12_gram3_right 0 0 1 8 (75137100611486) false = box12133_12_gram29_left := by decide +kernel

def box12133_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram3_right 0 0 1 8 (75137100611486) true).map Grid.toRows)
def box12133_12_gram29_right : Option (Grid 12) := box12133_12_gram29_rightRows.map Grid.ofRows
theorem box12133_12_gram29_right_eq : splitChild? row12133Orientation.signs box12133_12_gram3_right 0 0 1 8 (75137100611486) true = box12133_12_gram29_right := by decide +kernel

theorem box12133_12_gram85_run : box12133_12_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram1_right

def box12133_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram1_right 0 0 4 8 (102312193020560) false).map Grid.toRows)
def box12133_12_gram85_left : Option (Grid 12) := box12133_12_gram85_leftRows.map Grid.ofRows
theorem box12133_12_gram85_left_eq : splitChild? row12133Orientation.signs box12133_12_gram1_right 0 0 4 8 (102312193020560) false = box12133_12_gram85_left := by decide +kernel

def box12133_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram1_right 0 0 4 8 (102312193020560) true).map Grid.toRows)
def box12133_12_gram85_right : Option (Grid 12) := box12133_12_gram85_rightRows.map Grid.ofRows
theorem box12133_12_gram85_right_eq : splitChild? row12133Orientation.signs box12133_12_gram1_right 0 0 4 8 (102312193020560) true = box12133_12_gram85_right := by decide +kernel

theorem box12133_12_gram86_run : box12133_12_gram85_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram85_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram85_left

def box12133_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram85_left 0 0 1 10 (72088758595503) false).map Grid.toRows)
def box12133_12_gram86_left : Option (Grid 12) := box12133_12_gram86_leftRows.map Grid.ofRows
theorem box12133_12_gram86_left_eq : splitChild? row12133Orientation.signs box12133_12_gram85_left 0 0 1 10 (72088758595503) false = box12133_12_gram86_left := by decide +kernel

def box12133_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram85_left 0 0 1 10 (72088758595503) true).map Grid.toRows)
def box12133_12_gram86_right : Option (Grid 12) := box12133_12_gram86_rightRows.map Grid.ofRows
theorem box12133_12_gram86_right_eq : splitChild? row12133Orientation.signs box12133_12_gram85_left 0 0 1 10 (72088758595503) true = box12133_12_gram86_right := by decide +kernel

theorem box12133_12_gram87_run : box12133_12_gram86_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram86_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram86_left

def box12133_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram86_left 0 0 1 8 (164106066822922) false).map Grid.toRows)
def box12133_12_gram87_left : Option (Grid 12) := box12133_12_gram87_leftRows.map Grid.ofRows
theorem box12133_12_gram87_left_eq : splitChild? row12133Orientation.signs box12133_12_gram86_left 0 0 1 8 (164106066822922) false = box12133_12_gram87_left := by decide +kernel

def box12133_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram86_left 0 0 1 8 (164106066822922) true).map Grid.toRows)
def box12133_12_gram87_right : Option (Grid 12) := box12133_12_gram87_rightRows.map Grid.ofRows
theorem box12133_12_gram87_right_eq : splitChild? row12133Orientation.signs box12133_12_gram86_left 0 0 1 8 (164106066822922) true = box12133_12_gram87_right := by decide +kernel

theorem box12133_12_gram88_run : box12133_12_gram87_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram87_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram87_left

def box12133_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram87_left 0 0 4 8 (64450177252509) false).map Grid.toRows)
def box12133_12_gram88_left : Option (Grid 12) := box12133_12_gram88_leftRows.map Grid.ofRows
theorem box12133_12_gram88_left_eq : splitChild? row12133Orientation.signs box12133_12_gram87_left 0 0 4 8 (64450177252509) false = box12133_12_gram88_left := by decide +kernel

def box12133_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram87_left 0 0 4 8 (64450177252509) true).map Grid.toRows)
def box12133_12_gram88_right : Option (Grid 12) := box12133_12_gram88_rightRows.map Grid.ofRows
theorem box12133_12_gram88_right_eq : splitChild? row12133Orientation.signs box12133_12_gram87_left 0 0 4 8 (64450177252509) true = box12133_12_gram88_right := by decide +kernel

def box12133_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram87_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_12_gram149_run0 : Option (Grid 12) := box12133_12_gram149_run0Rows.map Grid.ofRows
theorem box12133_12_gram149_run0_eq : (box12133_12_gram87_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_12_gram149_run0 := by decide +kernel

theorem box12133_12_gram149_run : box12133_12_gram87_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_12_gram149_run0 :=
  box12133_12_gram149_run0_eq

def box12133_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram149_run0 0 0 4 8 (67882384651564) false).map Grid.toRows)
def box12133_12_gram149_left : Option (Grid 12) := box12133_12_gram149_leftRows.map Grid.ofRows
theorem box12133_12_gram149_left_eq : splitChild? row12133Orientation.signs box12133_12_gram149_run0 0 0 4 8 (67882384651564) false = box12133_12_gram149_left := by decide +kernel

def box12133_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram149_run0 0 0 4 8 (67882384651564) true).map Grid.toRows)
def box12133_12_gram149_right : Option (Grid 12) := box12133_12_gram149_rightRows.map Grid.ofRows
theorem box12133_12_gram149_right_eq : splitChild? row12133Orientation.signs box12133_12_gram149_run0 0 0 4 8 (67882384651564) true = box12133_12_gram149_right := by decide +kernel

def box12133_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram149_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
def box12133_12_gram159_run0 : Option (Grid 12) := box12133_12_gram159_run0Rows.map Grid.ofRows
theorem box12133_12_gram159_run0_eq : (box12133_12_gram149_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_12_gram159_run0 := by decide +kernel

theorem box12133_12_gram159_run : box12133_12_gram149_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_12_gram159_run0 :=
  box12133_12_gram159_run0_eq

def box12133_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram159_run0 0 0 1 10 (49338460039980) false).map Grid.toRows)
def box12133_12_gram159_left : Option (Grid 12) := box12133_12_gram159_leftRows.map Grid.ofRows
theorem box12133_12_gram159_left_eq : splitChild? row12133Orientation.signs box12133_12_gram159_run0 0 0 1 10 (49338460039980) false = box12133_12_gram159_left := by decide +kernel

def box12133_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram159_run0 0 0 1 10 (49338460039980) true).map Grid.toRows)
def box12133_12_gram159_right : Option (Grid 12) := box12133_12_gram159_rightRows.map Grid.ofRows
theorem box12133_12_gram159_right_eq : splitChild? row12133Orientation.signs box12133_12_gram159_run0 0 0 1 10 (49338460039980) true = box12133_12_gram159_right := by decide +kernel

theorem box12133_12_gram190_run : box12133_12_gram86_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram86_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram86_right

def box12133_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram86_right 0 0 1 8 (164106066822922) false).map Grid.toRows)
def box12133_12_gram190_left : Option (Grid 12) := box12133_12_gram190_leftRows.map Grid.ofRows
theorem box12133_12_gram190_left_eq : splitChild? row12133Orientation.signs box12133_12_gram86_right 0 0 1 8 (164106066822922) false = box12133_12_gram190_left := by decide +kernel

def box12133_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram86_right 0 0 1 8 (164106066822922) true).map Grid.toRows)
def box12133_12_gram190_right : Option (Grid 12) := box12133_12_gram190_rightRows.map Grid.ofRows
theorem box12133_12_gram190_right_eq : splitChild? row12133Orientation.signs box12133_12_gram86_right 0 0 1 8 (164106066822922) true = box12133_12_gram190_right := by decide +kernel

def box12133_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_12_gram256_run0 : Option (Grid 12) := box12133_12_gram256_run0Rows.map Grid.ofRows
theorem box12133_12_gram256_run0_eq : (box12133_12_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_12_gram256_run0 := by decide +kernel

theorem box12133_12_gram256_run : box12133_12_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_12_gram256_run0 :=
  box12133_12_gram256_run0_eq

def box12133_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_run0 0 0 1 8 (119621583717204) false).map Grid.toRows)
def box12133_12_gram256_left : Option (Grid 12) := box12133_12_gram256_leftRows.map Grid.ofRows
theorem box12133_12_gram256_left_eq : splitChild? row12133Orientation.signs box12133_12_gram256_run0 0 0 1 8 (119621583717204) false = box12133_12_gram256_left := by decide +kernel

def box12133_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_run0 0 0 1 8 (119621583717204) true).map Grid.toRows)
def box12133_12_gram256_right : Option (Grid 12) := box12133_12_gram256_rightRows.map Grid.ofRows
theorem box12133_12_gram256_right_eq : splitChild? row12133Orientation.signs box12133_12_gram256_run0 0 0 1 8 (119621583717204) true = box12133_12_gram256_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
