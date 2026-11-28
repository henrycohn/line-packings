module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_25_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208405831975173, 208590549928640)))).map Grid.toRows)
def box30328_25_start : Option (Grid 12) := box30328_25_startRows.map Grid.ofRows
theorem box30328_25_start_eq : (some (angleStart row30328Pattern row30328Cuts (208405831975173, 208590549928640))) = box30328_25_start := by decide +kernel

def box30328_25_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_25_gram0_run0 : Option (Grid 12) := box30328_25_gram0_run0Rows.map Grid.ofRows
theorem box30328_25_gram0_run0_eq : (box30328_25_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_25_gram0_run0 := by decide +kernel

theorem box30328_25_gram0_run : box30328_25_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_25_gram0_run0 :=
  box30328_25_gram0_run0_eq

def box30328_25_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_run0 0 0 0 5 (117862767139859) false).map Grid.toRows)
def box30328_25_gram0_left : Option (Grid 12) := box30328_25_gram0_leftRows.map Grid.ofRows
theorem box30328_25_gram0_left_eq : splitChild? row30328Orientation.signs box30328_25_gram0_run0 0 0 0 5 (117862767139859) false = box30328_25_gram0_left := by decide +kernel

def box30328_25_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_run0 0 0 0 5 (117862767139859) true).map Grid.toRows)
def box30328_25_gram0_right : Option (Grid 12) := box30328_25_gram0_rightRows.map Grid.ofRows
theorem box30328_25_gram0_right_eq : splitChild? row30328Orientation.signs box30328_25_gram0_run0 0 0 0 5 (117862767139859) true = box30328_25_gram0_right := by decide +kernel

theorem box30328_25_gram1_run : box30328_25_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram0_left

def box30328_25_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_left 0 0 0 7 (117862767139859) false).map Grid.toRows)
def box30328_25_gram1_left : Option (Grid 12) := box30328_25_gram1_leftRows.map Grid.ofRows
theorem box30328_25_gram1_left_eq : splitChild? row30328Orientation.signs box30328_25_gram0_left 0 0 0 7 (117862767139859) false = box30328_25_gram1_left := by decide +kernel

def box30328_25_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_left 0 0 0 7 (117862767139859) true).map Grid.toRows)
def box30328_25_gram1_right : Option (Grid 12) := box30328_25_gram1_rightRows.map Grid.ofRows
theorem box30328_25_gram1_right_eq : splitChild? row30328Orientation.signs box30328_25_gram0_left 0 0 0 7 (117862767139859) true = box30328_25_gram1_right := by decide +kernel

theorem box30328_25_gram2_run : box30328_25_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram1_left

def box30328_25_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram1_left 0 0 5 7 (-126559295968870) false).map Grid.toRows)
def box30328_25_gram2_left : Option (Grid 12) := box30328_25_gram2_leftRows.map Grid.ofRows
theorem box30328_25_gram2_left_eq : splitChild? row30328Orientation.signs box30328_25_gram1_left 0 0 5 7 (-126559295968870) false = box30328_25_gram2_left := by decide +kernel

def box30328_25_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram1_left 0 0 5 7 (-126559295968870) true).map Grid.toRows)
def box30328_25_gram2_right : Option (Grid 12) := box30328_25_gram2_rightRows.map Grid.ofRows
theorem box30328_25_gram2_right_eq : splitChild? row30328Orientation.signs box30328_25_gram1_left 0 0 5 7 (-126559295968870) true = box30328_25_gram2_right := by decide +kernel

theorem box30328_25_gram3_run : box30328_25_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram2_left

def box30328_25_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram2_left 0 0 0 5 (72498875745468) false).map Grid.toRows)
def box30328_25_gram3_left : Option (Grid 12) := box30328_25_gram3_leftRows.map Grid.ofRows
theorem box30328_25_gram3_left_eq : splitChild? row30328Orientation.signs box30328_25_gram2_left 0 0 0 5 (72498875745468) false = box30328_25_gram3_left := by decide +kernel

def box30328_25_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram2_left 0 0 0 5 (72498875745468) true).map Grid.toRows)
def box30328_25_gram3_right : Option (Grid 12) := box30328_25_gram3_rightRows.map Grid.ofRows
theorem box30328_25_gram3_right_eq : splitChild? row30328Orientation.signs box30328_25_gram2_left 0 0 0 5 (72498875745468) true = box30328_25_gram3_right := by decide +kernel

def box30328_25_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_25_gram5_run0 : Option (Grid 12) := box30328_25_gram5_run0Rows.map Grid.ofRows
theorem box30328_25_gram5_run0_eq : (box30328_25_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram5_run0 := by decide +kernel

theorem box30328_25_gram5_run : box30328_25_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram5_run0 :=
  box30328_25_gram5_run0_eq

def box30328_25_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram5_run0 0 0 0 7 (72498875745468) false).map Grid.toRows)
def box30328_25_gram5_left : Option (Grid 12) := box30328_25_gram5_leftRows.map Grid.ofRows
theorem box30328_25_gram5_left_eq : splitChild? row30328Orientation.signs box30328_25_gram5_run0 0 0 0 7 (72498875745468) false = box30328_25_gram5_left := by decide +kernel

def box30328_25_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram5_run0 0 0 0 7 (72498875745468) true).map Grid.toRows)
def box30328_25_gram5_right : Option (Grid 12) := box30328_25_gram5_rightRows.map Grid.ofRows
theorem box30328_25_gram5_right_eq : splitChild? row30328Orientation.signs box30328_25_gram5_run0 0 0 0 7 (72498875745468) true = box30328_25_gram5_right := by decide +kernel

def box30328_25_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_25_gram13_run0 : Option (Grid 12) := box30328_25_gram13_run0Rows.map Grid.ofRows
theorem box30328_25_gram13_run0_eq : (box30328_25_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_25_gram13_run0 := by decide +kernel

theorem box30328_25_gram13_run : box30328_25_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_25_gram13_run0 :=
  box30328_25_gram13_run0_eq

def box30328_25_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram13_run0 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram13_left : Option (Grid 12) := box30328_25_gram13_leftRows.map Grid.ofRows
theorem box30328_25_gram13_left_eq : splitChild? row30328Orientation.signs box30328_25_gram13_run0 0 0 5 7 (-167574922948755) false = box30328_25_gram13_left := by decide +kernel

def box30328_25_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram13_run0 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram13_right : Option (Grid 12) := box30328_25_gram13_rightRows.map Grid.ofRows
theorem box30328_25_gram13_right_eq : splitChild? row30328Orientation.signs box30328_25_gram13_run0 0 0 5 7 (-167574922948755) true = box30328_25_gram13_right := by decide +kernel

def box30328_25_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_25_gram14_run0 : Option (Grid 12) := box30328_25_gram14_run0Rows.map Grid.ofRows
theorem box30328_25_gram14_run0_eq : (box30328_25_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_25_gram14_run0 := by decide +kernel

theorem box30328_25_gram14_run : box30328_25_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_25_gram14_run0 :=
  box30328_25_gram14_run0_eq

def box30328_25_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram14_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
def box30328_25_gram14_left : Option (Grid 12) := box30328_25_gram14_leftRows.map Grid.ofRows
theorem box30328_25_gram14_left_eq : splitChild? row30328Orientation.signs box30328_25_gram14_run0 0 0 0 5 (95180821442663) false = box30328_25_gram14_left := by decide +kernel

def box30328_25_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram14_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
def box30328_25_gram14_right : Option (Grid 12) := box30328_25_gram14_rightRows.map Grid.ofRows
theorem box30328_25_gram14_right_eq : splitChild? row30328Orientation.signs box30328_25_gram14_run0 0 0 0 5 (95180821442663) true = box30328_25_gram14_right := by decide +kernel

def box30328_25_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram14_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_25_gram32_run0 : Option (Grid 12) := box30328_25_gram32_run0Rows.map Grid.ofRows
theorem box30328_25_gram32_run0_eq : (box30328_25_gram14_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram32_run0 := by decide +kernel

theorem box30328_25_gram32_run : box30328_25_gram14_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram32_run0 :=
  box30328_25_gram32_run0_eq

def box30328_25_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram32_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
def box30328_25_gram32_left : Option (Grid 12) := box30328_25_gram32_leftRows.map Grid.ofRows
theorem box30328_25_gram32_left_eq : splitChild? row30328Orientation.signs box30328_25_gram32_run0 0 0 0 7 (95180821442663) false = box30328_25_gram32_left := by decide +kernel

def box30328_25_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram32_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
def box30328_25_gram32_right : Option (Grid 12) := box30328_25_gram32_rightRows.map Grid.ofRows
theorem box30328_25_gram32_right_eq : splitChild? row30328Orientation.signs box30328_25_gram32_run0 0 0 0 7 (95180821442663) true = box30328_25_gram32_right := by decide +kernel

def box30328_25_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram32_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_25_gram44_run0 : Option (Grid 12) := box30328_25_gram44_run0Rows.map Grid.ofRows
theorem box30328_25_gram44_run0_eq : (box30328_25_gram32_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_25_gram44_run0 := by decide +kernel

theorem box30328_25_gram44_run : box30328_25_gram32_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_25_gram44_run0 :=
  box30328_25_gram44_run0_eq

def box30328_25_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram44_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
def box30328_25_gram44_left : Option (Grid 12) := box30328_25_gram44_leftRows.map Grid.ofRows
theorem box30328_25_gram44_left_eq : splitChild? row30328Orientation.signs box30328_25_gram44_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram44_left := by decide +kernel

def box30328_25_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram44_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
def box30328_25_gram44_right : Option (Grid 12) := box30328_25_gram44_rightRows.map Grid.ofRows
theorem box30328_25_gram44_right_eq : splitChild? row30328Orientation.signs box30328_25_gram44_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram44_right := by decide +kernel

def box30328_25_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_25_gram93_run0 : Option (Grid 12) := box30328_25_gram93_run0Rows.map Grid.ofRows
theorem box30328_25_gram93_run0_eq : (box30328_25_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_25_gram93_run0 := by decide +kernel

theorem box30328_25_gram93_run : box30328_25_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_25_gram93_run0 :=
  box30328_25_gram93_run0_eq

def box30328_25_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram93_run0 0 0 5 7 (-126559295968870) false).map Grid.toRows)
def box30328_25_gram93_left : Option (Grid 12) := box30328_25_gram93_leftRows.map Grid.ofRows
theorem box30328_25_gram93_left_eq : splitChild? row30328Orientation.signs box30328_25_gram93_run0 0 0 5 7 (-126559295968870) false = box30328_25_gram93_left := by decide +kernel

def box30328_25_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram93_run0 0 0 5 7 (-126559295968870) true).map Grid.toRows)
def box30328_25_gram93_right : Option (Grid 12) := box30328_25_gram93_rightRows.map Grid.ofRows
theorem box30328_25_gram93_right_eq : splitChild? row30328Orientation.signs box30328_25_gram93_run0 0 0 5 7 (-126559295968870) true = box30328_25_gram93_right := by decide +kernel

theorem box30328_25_gram94_run : box30328_25_gram93_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram93_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram93_left

def box30328_25_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram93_left 0 0 0 5 (72498875745468) false).map Grid.toRows)
def box30328_25_gram94_left : Option (Grid 12) := box30328_25_gram94_leftRows.map Grid.ofRows
theorem box30328_25_gram94_left_eq : splitChild? row30328Orientation.signs box30328_25_gram93_left 0 0 0 5 (72498875745468) false = box30328_25_gram94_left := by decide +kernel

def box30328_25_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram93_left 0 0 0 5 (72498875745468) true).map Grid.toRows)
def box30328_25_gram94_right : Option (Grid 12) := box30328_25_gram94_rightRows.map Grid.ofRows
theorem box30328_25_gram94_right_eq : splitChild? row30328Orientation.signs box30328_25_gram93_left 0 0 0 5 (72498875745468) true = box30328_25_gram94_right := by decide +kernel

theorem box30328_25_gram96_run : box30328_25_gram94_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram94_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram94_right

def box30328_25_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram94_right 0 0 0 7 (163226658534249) false).map Grid.toRows)
def box30328_25_gram96_left : Option (Grid 12) := box30328_25_gram96_leftRows.map Grid.ofRows
theorem box30328_25_gram96_left_eq : splitChild? row30328Orientation.signs box30328_25_gram94_right 0 0 0 7 (163226658534249) false = box30328_25_gram96_left := by decide +kernel

def box30328_25_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram94_right 0 0 0 7 (163226658534249) true).map Grid.toRows)
def box30328_25_gram96_right : Option (Grid 12) := box30328_25_gram96_rightRows.map Grid.ofRows
theorem box30328_25_gram96_right_eq : splitChild? row30328Orientation.signs box30328_25_gram94_right 0 0 0 7 (163226658534249) true = box30328_25_gram96_right := by decide +kernel

def box30328_25_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram96_left.bind (run row30328Orientation.signs 2 0x80733270))).map Grid.toRows)
def box30328_25_gram97_run0 : Option (Grid 12) := box30328_25_gram97_run0Rows.map Grid.ofRows
theorem box30328_25_gram97_run0_eq : (box30328_25_gram96_left.bind (run row30328Orientation.signs 2 0x80733270)) = box30328_25_gram97_run0 := by decide +kernel

theorem box30328_25_gram97_run : box30328_25_gram96_left.bind (run row30328Orientation.signs 2 0x80733270) = box30328_25_gram97_run0 :=
  box30328_25_gram97_run0_eq

def box30328_25_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram97_run0 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram97_left : Option (Grid 12) := box30328_25_gram97_leftRows.map Grid.ofRows
theorem box30328_25_gram97_left_eq : splitChild? row30328Orientation.signs box30328_25_gram97_run0 0 0 5 7 (-167574922948755) false = box30328_25_gram97_left := by decide +kernel

def box30328_25_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram97_run0 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram97_right : Option (Grid 12) := box30328_25_gram97_rightRows.map Grid.ofRows
theorem box30328_25_gram97_right_eq : splitChild? row30328Orientation.signs box30328_25_gram97_run0 0 0 5 7 (-167574922948755) true = box30328_25_gram97_right := by decide +kernel

theorem box30328_25_gram162_run : box30328_25_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram0_right

def box30328_25_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_right 0 0 0 7 (117862767139859) false).map Grid.toRows)
def box30328_25_gram162_left : Option (Grid 12) := box30328_25_gram162_leftRows.map Grid.ofRows
theorem box30328_25_gram162_left_eq : splitChild? row30328Orientation.signs box30328_25_gram0_right 0 0 0 7 (117862767139859) false = box30328_25_gram162_left := by decide +kernel

def box30328_25_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram0_right 0 0 0 7 (117862767139859) true).map Grid.toRows)
def box30328_25_gram162_right : Option (Grid 12) := box30328_25_gram162_rightRows.map Grid.ofRows
theorem box30328_25_gram162_right_eq : splitChild? row30328Orientation.signs box30328_25_gram0_right 0 0 0 7 (117862767139859) true = box30328_25_gram162_right := by decide +kernel

theorem box30328_25_gram163_run : box30328_25_gram162_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram162_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram162_left

def box30328_25_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram162_left 0 0 5 7 (-126559295968870) false).map Grid.toRows)
def box30328_25_gram163_left : Option (Grid 12) := box30328_25_gram163_leftRows.map Grid.ofRows
theorem box30328_25_gram163_left_eq : splitChild? row30328Orientation.signs box30328_25_gram162_left 0 0 5 7 (-126559295968870) false = box30328_25_gram163_left := by decide +kernel

def box30328_25_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram162_left 0 0 5 7 (-126559295968870) true).map Grid.toRows)
def box30328_25_gram163_right : Option (Grid 12) := box30328_25_gram163_rightRows.map Grid.ofRows
theorem box30328_25_gram163_right_eq : splitChild? row30328Orientation.signs box30328_25_gram162_left 0 0 5 7 (-126559295968870) true = box30328_25_gram163_right := by decide +kernel

theorem box30328_25_gram164_run : box30328_25_gram163_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram163_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram163_left

def box30328_25_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram163_left 0 0 0 5 (163226658534249) false).map Grid.toRows)
def box30328_25_gram164_left : Option (Grid 12) := box30328_25_gram164_leftRows.map Grid.ofRows
theorem box30328_25_gram164_left_eq : splitChild? row30328Orientation.signs box30328_25_gram163_left 0 0 0 5 (163226658534249) false = box30328_25_gram164_left := by decide +kernel

def box30328_25_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram163_left 0 0 0 5 (163226658534249) true).map Grid.toRows)
def box30328_25_gram164_right : Option (Grid 12) := box30328_25_gram164_rightRows.map Grid.ofRows
theorem box30328_25_gram164_right_eq : splitChild? row30328Orientation.signs box30328_25_gram163_left 0 0 0 5 (163226658534249) true = box30328_25_gram164_right := by decide +kernel

theorem box30328_25_gram165_run : box30328_25_gram164_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram164_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram164_left

def box30328_25_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram164_left 0 0 0 7 (72498875745468) false).map Grid.toRows)
def box30328_25_gram165_left : Option (Grid 12) := box30328_25_gram165_leftRows.map Grid.ofRows
theorem box30328_25_gram165_left_eq : splitChild? row30328Orientation.signs box30328_25_gram164_left 0 0 0 7 (72498875745468) false = box30328_25_gram165_left := by decide +kernel

def box30328_25_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram164_left 0 0 0 7 (72498875745468) true).map Grid.toRows)
def box30328_25_gram165_right : Option (Grid 12) := box30328_25_gram165_rightRows.map Grid.ofRows
theorem box30328_25_gram165_right_eq : splitChild? row30328Orientation.signs box30328_25_gram164_left 0 0 0 7 (72498875745468) true = box30328_25_gram165_right := by decide +kernel

theorem box30328_25_gram166_run : box30328_25_gram165_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram165_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram165_left

def box30328_25_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram165_left 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram166_left : Option (Grid 12) := box30328_25_gram166_leftRows.map Grid.ofRows
theorem box30328_25_gram166_left_eq : splitChild? row30328Orientation.signs box30328_25_gram165_left 0 0 5 7 (-167574922948755) false = box30328_25_gram166_left := by decide +kernel

def box30328_25_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram165_left 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram166_right : Option (Grid 12) := box30328_25_gram166_rightRows.map Grid.ofRows
theorem box30328_25_gram166_right_eq : splitChild? row30328Orientation.signs box30328_25_gram165_left 0 0 5 7 (-167574922948755) true = box30328_25_gram166_right := by decide +kernel

theorem box30328_25_gram195_run : box30328_25_gram165_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram165_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram165_right

def box30328_25_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram165_right 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram195_left : Option (Grid 12) := box30328_25_gram195_leftRows.map Grid.ofRows
theorem box30328_25_gram195_left_eq : splitChild? row30328Orientation.signs box30328_25_gram165_right 0 0 5 7 (-167574922948755) false = box30328_25_gram195_left := by decide +kernel

def box30328_25_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram165_right 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram195_right : Option (Grid 12) := box30328_25_gram195_rightRows.map Grid.ofRows
theorem box30328_25_gram195_right_eq : splitChild? row30328Orientation.signs box30328_25_gram165_right 0 0 5 7 (-167574922948755) true = box30328_25_gram195_right := by decide +kernel

theorem box30328_25_gram196_run : box30328_25_gram195_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram195_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram195_left

def box30328_25_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram195_left 0 0 0 7 (95180821442663) false).map Grid.toRows)
def box30328_25_gram196_left : Option (Grid 12) := box30328_25_gram196_leftRows.map Grid.ofRows
theorem box30328_25_gram196_left_eq : splitChild? row30328Orientation.signs box30328_25_gram195_left 0 0 0 7 (95180821442663) false = box30328_25_gram196_left := by decide +kernel

def box30328_25_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram195_left 0 0 0 7 (95180821442663) true).map Grid.toRows)
def box30328_25_gram196_right : Option (Grid 12) := box30328_25_gram196_rightRows.map Grid.ofRows
theorem box30328_25_gram196_right_eq : splitChild? row30328Orientation.signs box30328_25_gram195_left 0 0 0 7 (95180821442663) true = box30328_25_gram196_right := by decide +kernel

theorem box30328_25_gram197_run : box30328_25_gram196_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram196_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram196_left

def box30328_25_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram196_left 0 0 0 5 (140544712837054) false).map Grid.toRows)
def box30328_25_gram197_left : Option (Grid 12) := box30328_25_gram197_leftRows.map Grid.ofRows
theorem box30328_25_gram197_left_eq : splitChild? row30328Orientation.signs box30328_25_gram196_left 0 0 0 5 (140544712837054) false = box30328_25_gram197_left := by decide +kernel

def box30328_25_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram196_left 0 0 0 5 (140544712837054) true).map Grid.toRows)
def box30328_25_gram197_right : Option (Grid 12) := box30328_25_gram197_rightRows.map Grid.ofRows
theorem box30328_25_gram197_right_eq : splitChild? row30328Orientation.signs box30328_25_gram196_left 0 0 0 5 (140544712837054) true = box30328_25_gram197_right := by decide +kernel

def box30328_25_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram197_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_25_gram198_run0 : Option (Grid 12) := box30328_25_gram198_run0Rows.map Grid.ofRows
theorem box30328_25_gram198_run0_eq : (box30328_25_gram197_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram198_run0 := by decide +kernel

theorem box30328_25_gram198_run : box30328_25_gram197_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram198_run0 :=
  box30328_25_gram198_run0_eq

def box30328_25_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram198_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
def box30328_25_gram198_left : Option (Grid 12) := box30328_25_gram198_leftRows.map Grid.ofRows
theorem box30328_25_gram198_left_eq : splitChild? row30328Orientation.signs box30328_25_gram198_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram198_left := by decide +kernel

def box30328_25_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram198_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
def box30328_25_gram198_right : Option (Grid 12) := box30328_25_gram198_rightRows.map Grid.ofRows
theorem box30328_25_gram198_right_eq : splitChild? row30328Orientation.signs box30328_25_gram198_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram198_right := by decide +kernel

def box30328_25_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram198_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_25_gram199_run0 : Option (Grid 12) := box30328_25_gram199_run0Rows.map Grid.ofRows
theorem box30328_25_gram199_run0_eq : (box30328_25_gram198_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_25_gram199_run0 := by decide +kernel

theorem box30328_25_gram199_run : box30328_25_gram198_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_25_gram199_run0 :=
  box30328_25_gram199_run0_eq

def box30328_25_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram199_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
def box30328_25_gram199_left : Option (Grid 12) := box30328_25_gram199_leftRows.map Grid.ofRows
theorem box30328_25_gram199_left_eq : splitChild? row30328Orientation.signs box30328_25_gram199_run0 0 0 0 5 (129203739988456) false = box30328_25_gram199_left := by decide +kernel

def box30328_25_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram199_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
def box30328_25_gram199_right : Option (Grid 12) := box30328_25_gram199_rightRows.map Grid.ofRows
theorem box30328_25_gram199_right_eq : splitChild? row30328Orientation.signs box30328_25_gram199_run0 0 0 0 5 (129203739988456) true = box30328_25_gram199_right := by decide +kernel

def box30328_25_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram197_right.bind (run row30328Orientation.signs 3 0x615240512150))).map Grid.toRows)
def box30328_25_gram223_run0 : Option (Grid 12) := box30328_25_gram223_run0Rows.map Grid.ofRows
theorem box30328_25_gram223_run0_eq : (box30328_25_gram197_right.bind (run row30328Orientation.signs 3 0x615240512150)) = box30328_25_gram223_run0 := by decide +kernel

theorem box30328_25_gram223_run : box30328_25_gram197_right.bind (run row30328Orientation.signs 3 0x615240512150) = box30328_25_gram223_run0 :=
  box30328_25_gram223_run0_eq

def box30328_25_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram223_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
def box30328_25_gram223_left : Option (Grid 12) := box30328_25_gram223_leftRows.map Grid.ofRows
theorem box30328_25_gram223_left_eq : splitChild? row30328Orientation.signs box30328_25_gram223_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram223_left := by decide +kernel

def box30328_25_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram223_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
def box30328_25_gram223_right : Option (Grid 12) := box30328_25_gram223_rightRows.map Grid.ofRows
theorem box30328_25_gram223_right_eq : splitChild? row30328Orientation.signs box30328_25_gram223_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram223_right := by decide +kernel

def box30328_25_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram196_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_25_gram244_run0 : Option (Grid 12) := box30328_25_gram244_run0Rows.map Grid.ofRows
theorem box30328_25_gram244_run0_eq : (box30328_25_gram196_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_25_gram244_run0 := by decide +kernel

theorem box30328_25_gram244_run : box30328_25_gram196_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_25_gram244_run0 :=
  box30328_25_gram244_run0_eq

def box30328_25_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
def box30328_25_gram244_left : Option (Grid 12) := box30328_25_gram244_leftRows.map Grid.ofRows
theorem box30328_25_gram244_left_eq : splitChild? row30328Orientation.signs box30328_25_gram244_run0 0 0 0 5 (140544712837054) false = box30328_25_gram244_left := by decide +kernel

def box30328_25_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
def box30328_25_gram244_right : Option (Grid 12) := box30328_25_gram244_rightRows.map Grid.ofRows
theorem box30328_25_gram244_right_eq : splitChild? row30328Orientation.signs box30328_25_gram244_run0 0 0 0 5 (140544712837054) true = box30328_25_gram244_right := by decide +kernel

theorem box30328_25_gram245_run : box30328_25_gram244_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram244_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram244_left

def box30328_25_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_left 0 0 5 7 (-188082736438698) false).map Grid.toRows)
def box30328_25_gram245_left : Option (Grid 12) := box30328_25_gram245_leftRows.map Grid.ofRows
theorem box30328_25_gram245_left_eq : splitChild? row30328Orientation.signs box30328_25_gram244_left 0 0 5 7 (-188082736438698) false = box30328_25_gram245_left := by decide +kernel

def box30328_25_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_left 0 0 5 7 (-188082736438698) true).map Grid.toRows)
def box30328_25_gram245_right : Option (Grid 12) := box30328_25_gram245_rightRows.map Grid.ofRows
theorem box30328_25_gram245_right_eq : splitChild? row30328Orientation.signs box30328_25_gram244_left 0 0 5 7 (-188082736438698) true = box30328_25_gram245_right := by decide +kernel

def box30328_25_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram195_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_25_gram295_run0 : Option (Grid 12) := box30328_25_gram295_run0Rows.map Grid.ofRows
theorem box30328_25_gram295_run0_eq : (box30328_25_gram195_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_25_gram295_run0 := by decide +kernel

theorem box30328_25_gram295_run : box30328_25_gram195_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_25_gram295_run0 :=
  box30328_25_gram295_run0_eq

def box30328_25_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram295_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
def box30328_25_gram295_left : Option (Grid 12) := box30328_25_gram295_leftRows.map Grid.ofRows
theorem box30328_25_gram295_left_eq : splitChild? row30328Orientation.signs box30328_25_gram295_run0 0 0 0 7 (95180821442663) false = box30328_25_gram295_left := by decide +kernel

def box30328_25_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram295_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
def box30328_25_gram295_right : Option (Grid 12) := box30328_25_gram295_rightRows.map Grid.ofRows
theorem box30328_25_gram295_right_eq : splitChild? row30328Orientation.signs box30328_25_gram295_run0 0 0 0 7 (95180821442663) true = box30328_25_gram295_right := by decide +kernel

def box30328_25_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram295_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_25_gram305_run0 : Option (Grid 12) := box30328_25_gram305_run0Rows.map Grid.ofRows
theorem box30328_25_gram305_run0_eq : (box30328_25_gram295_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_25_gram305_run0 := by decide +kernel

theorem box30328_25_gram305_run : box30328_25_gram295_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_25_gram305_run0 :=
  box30328_25_gram305_run0_eq

def box30328_25_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram305_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
def box30328_25_gram305_left : Option (Grid 12) := box30328_25_gram305_leftRows.map Grid.ofRows
theorem box30328_25_gram305_left_eq : splitChild? row30328Orientation.signs box30328_25_gram305_run0 0 0 0 5 (140544712837054) false = box30328_25_gram305_left := by decide +kernel

def box30328_25_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram305_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
def box30328_25_gram305_right : Option (Grid 12) := box30328_25_gram305_rightRows.map Grid.ofRows
theorem box30328_25_gram305_right_eq : splitChild? row30328Orientation.signs box30328_25_gram305_run0 0 0 0 5 (140544712837054) true = box30328_25_gram305_right := by decide +kernel

theorem box30328_25_gram342_run : box30328_25_gram164_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram164_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram164_right

def box30328_25_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram164_right 0 0 0 7 (72498875745468) false).map Grid.toRows)
def box30328_25_gram342_left : Option (Grid 12) := box30328_25_gram342_leftRows.map Grid.ofRows
theorem box30328_25_gram342_left_eq : splitChild? row30328Orientation.signs box30328_25_gram164_right 0 0 0 7 (72498875745468) false = box30328_25_gram342_left := by decide +kernel

def box30328_25_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram164_right 0 0 0 7 (72498875745468) true).map Grid.toRows)
def box30328_25_gram342_right : Option (Grid 12) := box30328_25_gram342_rightRows.map Grid.ofRows
theorem box30328_25_gram342_right_eq : splitChild? row30328Orientation.signs box30328_25_gram164_right 0 0 0 7 (72498875745468) true = box30328_25_gram342_right := by decide +kernel

theorem box30328_25_gram343_run : box30328_25_gram342_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram342_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram342_left

def box30328_25_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram342_left 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram343_left : Option (Grid 12) := box30328_25_gram343_leftRows.map Grid.ofRows
theorem box30328_25_gram343_left_eq : splitChild? row30328Orientation.signs box30328_25_gram342_left 0 0 5 7 (-167574922948755) false = box30328_25_gram343_left := by decide +kernel

def box30328_25_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram342_left 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram343_right : Option (Grid 12) := box30328_25_gram343_rightRows.map Grid.ofRows
theorem box30328_25_gram343_right_eq : splitChild? row30328Orientation.signs box30328_25_gram342_left 0 0 5 7 (-167574922948755) true = box30328_25_gram343_right := by decide +kernel

def box30328_25_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram343_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_25_gram344_run0 : Option (Grid 12) := box30328_25_gram344_run0Rows.map Grid.ofRows
theorem box30328_25_gram344_run0_eq : (box30328_25_gram343_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram344_run0 := by decide +kernel

theorem box30328_25_gram344_run : box30328_25_gram343_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram344_run0 :=
  box30328_25_gram344_run0_eq

def box30328_25_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram344_run0 0 0 0 5 (185908604231444) false).map Grid.toRows)
def box30328_25_gram344_left : Option (Grid 12) := box30328_25_gram344_leftRows.map Grid.ofRows
theorem box30328_25_gram344_left_eq : splitChild? row30328Orientation.signs box30328_25_gram344_run0 0 0 0 5 (185908604231444) false = box30328_25_gram344_left := by decide +kernel

def box30328_25_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram344_run0 0 0 0 5 (185908604231444) true).map Grid.toRows)
def box30328_25_gram344_right : Option (Grid 12) := box30328_25_gram344_rightRows.map Grid.ofRows
theorem box30328_25_gram344_right_eq : splitChild? row30328Orientation.signs box30328_25_gram344_run0 0 0 0 5 (185908604231444) true = box30328_25_gram344_right := by decide +kernel

def box30328_25_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram344_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_25_gram345_run0 : Option (Grid 12) := box30328_25_gram345_run0Rows.map Grid.ofRows
theorem box30328_25_gram345_run0_eq : (box30328_25_gram344_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_25_gram345_run0 := by decide +kernel

theorem box30328_25_gram345_run : box30328_25_gram344_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_25_gram345_run0 :=
  box30328_25_gram345_run0_eq

def box30328_25_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram345_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
def box30328_25_gram345_left : Option (Grid 12) := box30328_25_gram345_leftRows.map Grid.ofRows
theorem box30328_25_gram345_left_eq : splitChild? row30328Orientation.signs box30328_25_gram345_run0 0 0 0 7 (49816930048273) false = box30328_25_gram345_left := by decide +kernel

def box30328_25_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram345_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
def box30328_25_gram345_right : Option (Grid 12) := box30328_25_gram345_rightRows.map Grid.ofRows
theorem box30328_25_gram345_right_eq : splitChild? row30328Orientation.signs box30328_25_gram345_run0 0 0 0 7 (49816930048273) true = box30328_25_gram345_right := by decide +kernel

theorem box30328_25_gram379_run : box30328_25_gram343_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram343_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram343_right

def box30328_25_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram343_right 0 0 0 5 (185908604231444) false).map Grid.toRows)
def box30328_25_gram379_left : Option (Grid 12) := box30328_25_gram379_leftRows.map Grid.ofRows
theorem box30328_25_gram379_left_eq : splitChild? row30328Orientation.signs box30328_25_gram343_right 0 0 0 5 (185908604231444) false = box30328_25_gram379_left := by decide +kernel

def box30328_25_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram343_right 0 0 0 5 (185908604231444) true).map Grid.toRows)
def box30328_25_gram379_right : Option (Grid 12) := box30328_25_gram379_rightRows.map Grid.ofRows
theorem box30328_25_gram379_right_eq : splitChild? row30328Orientation.signs box30328_25_gram343_right 0 0 0 5 (185908604231444) true = box30328_25_gram379_right := by decide +kernel

def box30328_25_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram379_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_25_gram389_run0 : Option (Grid 12) := box30328_25_gram389_run0Rows.map Grid.ofRows
theorem box30328_25_gram389_run0_eq : (box30328_25_gram379_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_25_gram389_run0 := by decide +kernel

theorem box30328_25_gram389_run : box30328_25_gram379_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_25_gram389_run0 :=
  box30328_25_gram389_run0_eq

def box30328_25_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
def box30328_25_gram389_left : Option (Grid 12) := box30328_25_gram389_leftRows.map Grid.ofRows
theorem box30328_25_gram389_left_eq : splitChild? row30328Orientation.signs box30328_25_gram389_run0 0 0 0 7 (49816930048273) false = box30328_25_gram389_left := by decide +kernel

def box30328_25_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
def box30328_25_gram389_right : Option (Grid 12) := box30328_25_gram389_rightRows.map Grid.ofRows
theorem box30328_25_gram389_right_eq : splitChild? row30328Orientation.signs box30328_25_gram389_run0 0 0 0 7 (49816930048273) true = box30328_25_gram389_right := by decide +kernel

theorem box30328_25_gram397_run : box30328_25_gram389_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram389_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram389_right

def box30328_25_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_right 0 0 5 7 (-147067109458813) false).map Grid.toRows)
def box30328_25_gram397_left : Option (Grid 12) := box30328_25_gram397_leftRows.map Grid.ofRows
theorem box30328_25_gram397_left_eq : splitChild? row30328Orientation.signs box30328_25_gram389_right 0 0 5 7 (-147067109458813) false = box30328_25_gram397_left := by decide +kernel

def box30328_25_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_right 0 0 5 7 (-147067109458813) true).map Grid.toRows)
def box30328_25_gram397_right : Option (Grid 12) := box30328_25_gram397_rightRows.map Grid.ofRows
theorem box30328_25_gram397_right_eq : splitChild? row30328Orientation.signs box30328_25_gram389_right 0 0 5 7 (-147067109458813) true = box30328_25_gram397_right := by decide +kernel

def box30328_25_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram342_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_25_gram416_run0 : Option (Grid 12) := box30328_25_gram416_run0Rows.map Grid.ofRows
theorem box30328_25_gram416_run0_eq : (box30328_25_gram342_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_25_gram416_run0 := by decide +kernel

theorem box30328_25_gram416_run : box30328_25_gram342_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_25_gram416_run0 :=
  box30328_25_gram416_run0_eq

def box30328_25_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_run0 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram416_left : Option (Grid 12) := box30328_25_gram416_leftRows.map Grid.ofRows
theorem box30328_25_gram416_left_eq : splitChild? row30328Orientation.signs box30328_25_gram416_run0 0 0 5 7 (-167574922948755) false = box30328_25_gram416_left := by decide +kernel

def box30328_25_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_run0 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram416_right : Option (Grid 12) := box30328_25_gram416_rightRows.map Grid.ofRows
theorem box30328_25_gram416_right_eq : splitChild? row30328Orientation.signs box30328_25_gram416_run0 0 0 5 7 (-167574922948755) true = box30328_25_gram416_right := by decide +kernel

theorem box30328_25_gram430_run : box30328_25_gram416_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram416_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram416_right

def box30328_25_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_right 0 0 0 5 (185908604231444) false).map Grid.toRows)
def box30328_25_gram430_left : Option (Grid 12) := box30328_25_gram430_leftRows.map Grid.ofRows
theorem box30328_25_gram430_left_eq : splitChild? row30328Orientation.signs box30328_25_gram416_right 0 0 0 5 (185908604231444) false = box30328_25_gram430_left := by decide +kernel

def box30328_25_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_right 0 0 0 5 (185908604231444) true).map Grid.toRows)
def box30328_25_gram430_right : Option (Grid 12) := box30328_25_gram430_rightRows.map Grid.ofRows
theorem box30328_25_gram430_right_eq : splitChild? row30328Orientation.signs box30328_25_gram416_right 0 0 0 5 (185908604231444) true = box30328_25_gram430_right := by decide +kernel

def box30328_25_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram430_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
def box30328_25_gram431_run0 : Option (Grid 12) := box30328_25_gram431_run0Rows.map Grid.ofRows
theorem box30328_25_gram431_run0_eq : (box30328_25_gram430_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_25_gram431_run0 := by decide +kernel

theorem box30328_25_gram431_run : box30328_25_gram430_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_25_gram431_run0 :=
  box30328_25_gram431_run0_eq

def box30328_25_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram431_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
def box30328_25_gram431_left : Option (Grid 12) := box30328_25_gram431_leftRows.map Grid.ofRows
theorem box30328_25_gram431_left_eq : splitChild? row30328Orientation.signs box30328_25_gram431_run0 0 0 0 7 (95180821442663) false = box30328_25_gram431_left := by decide +kernel

def box30328_25_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram431_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
def box30328_25_gram431_right : Option (Grid 12) := box30328_25_gram431_rightRows.map Grid.ofRows
theorem box30328_25_gram431_right_eq : splitChild? row30328Orientation.signs box30328_25_gram431_run0 0 0 0 7 (95180821442663) true = box30328_25_gram431_right := by decide +kernel

theorem box30328_25_gram432_run : box30328_25_gram431_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram431_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram431_left

def box30328_25_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram431_left 0 0 5 7 (-147067109458813) false).map Grid.toRows)
def box30328_25_gram432_left : Option (Grid 12) := box30328_25_gram432_leftRows.map Grid.ofRows
theorem box30328_25_gram432_left_eq : splitChild? row30328Orientation.signs box30328_25_gram431_left 0 0 5 7 (-147067109458813) false = box30328_25_gram432_left := by decide +kernel

def box30328_25_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram431_left 0 0 5 7 (-147067109458813) true).map Grid.toRows)
def box30328_25_gram432_right : Option (Grid 12) := box30328_25_gram432_rightRows.map Grid.ofRows
theorem box30328_25_gram432_right_eq : splitChild? row30328Orientation.signs box30328_25_gram431_left 0 0 5 7 (-147067109458813) true = box30328_25_gram432_right := by decide +kernel

def box30328_25_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram431_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_25_gram449_run0 : Option (Grid 12) := box30328_25_gram449_run0Rows.map Grid.ofRows
theorem box30328_25_gram449_run0_eq : (box30328_25_gram431_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_25_gram449_run0 := by decide +kernel

theorem box30328_25_gram449_run : box30328_25_gram431_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_25_gram449_run0 :=
  box30328_25_gram449_run0_eq

def box30328_25_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram449_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
def box30328_25_gram449_left : Option (Grid 12) := box30328_25_gram449_leftRows.map Grid.ofRows
theorem box30328_25_gram449_left_eq : splitChild? row30328Orientation.signs box30328_25_gram449_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram449_left := by decide +kernel

def box30328_25_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram449_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
def box30328_25_gram449_right : Option (Grid 12) := box30328_25_gram449_rightRows.map Grid.ofRows
theorem box30328_25_gram449_right_eq : splitChild? row30328Orientation.signs box30328_25_gram449_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram449_right := by decide +kernel

theorem box30328_25_gram470_run : box30328_25_gram430_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram430_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram430_right

def box30328_25_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram430_right 0 0 0 7 (95180821442663) false).map Grid.toRows)
def box30328_25_gram470_left : Option (Grid 12) := box30328_25_gram470_leftRows.map Grid.ofRows
theorem box30328_25_gram470_left_eq : splitChild? row30328Orientation.signs box30328_25_gram430_right 0 0 0 7 (95180821442663) false = box30328_25_gram470_left := by decide +kernel

def box30328_25_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram430_right 0 0 0 7 (95180821442663) true).map Grid.toRows)
def box30328_25_gram470_right : Option (Grid 12) := box30328_25_gram470_rightRows.map Grid.ofRows
theorem box30328_25_gram470_right_eq : splitChild? row30328Orientation.signs box30328_25_gram430_right 0 0 0 7 (95180821442663) true = box30328_25_gram470_right := by decide +kernel

theorem box30328_25_gram471_run : box30328_25_gram470_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram470_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram470_left

def box30328_25_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram470_left 0 0 5 7 (-147067109458813) false).map Grid.toRows)
def box30328_25_gram471_left : Option (Grid 12) := box30328_25_gram471_leftRows.map Grid.ofRows
theorem box30328_25_gram471_left_eq : splitChild? row30328Orientation.signs box30328_25_gram470_left 0 0 5 7 (-147067109458813) false = box30328_25_gram471_left := by decide +kernel

def box30328_25_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram470_left 0 0 5 7 (-147067109458813) true).map Grid.toRows)
def box30328_25_gram471_right : Option (Grid 12) := box30328_25_gram471_rightRows.map Grid.ofRows
theorem box30328_25_gram471_right_eq : splitChild? row30328Orientation.signs box30328_25_gram470_left 0 0 5 7 (-147067109458813) true = box30328_25_gram471_right := by decide +kernel

def box30328_25_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram162_right.bind (run row30328Orientation.signs 10 0xa67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_25_gram548_run0 : Option (Grid 12) := box30328_25_gram548_run0Rows.map Grid.ofRows
theorem box30328_25_gram548_run0_eq : (box30328_25_gram162_right.bind (run row30328Orientation.signs 10 0xa67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_25_gram548_run0 := by decide +kernel

theorem box30328_25_gram548_run : box30328_25_gram162_right.bind (run row30328Orientation.signs 10 0xa67272a6a67272a6a67272a6a67272a6a0737230) = box30328_25_gram548_run0 :=
  box30328_25_gram548_run0_eq

def box30328_25_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram548_run0 0 0 5 7 (-126559295968870) false).map Grid.toRows)
def box30328_25_gram548_left : Option (Grid 12) := box30328_25_gram548_leftRows.map Grid.ofRows
theorem box30328_25_gram548_left_eq : splitChild? row30328Orientation.signs box30328_25_gram548_run0 0 0 5 7 (-126559295968870) false = box30328_25_gram548_left := by decide +kernel

def box30328_25_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram548_run0 0 0 5 7 (-126559295968870) true).map Grid.toRows)
def box30328_25_gram548_right : Option (Grid 12) := box30328_25_gram548_rightRows.map Grid.ofRows
theorem box30328_25_gram548_right_eq : splitChild? row30328Orientation.signs box30328_25_gram548_run0 0 0 5 7 (-126559295968870) true = box30328_25_gram548_right := by decide +kernel

theorem box30328_25_gram549_run : box30328_25_gram548_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram548_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram548_left

def box30328_25_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram548_left 0 0 0 5 (163226658534249) false).map Grid.toRows)
def box30328_25_gram549_left : Option (Grid 12) := box30328_25_gram549_leftRows.map Grid.ofRows
theorem box30328_25_gram549_left_eq : splitChild? row30328Orientation.signs box30328_25_gram548_left 0 0 0 5 (163226658534249) false = box30328_25_gram549_left := by decide +kernel

def box30328_25_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram548_left 0 0 0 5 (163226658534249) true).map Grid.toRows)
def box30328_25_gram549_right : Option (Grid 12) := box30328_25_gram549_rightRows.map Grid.ofRows
theorem box30328_25_gram549_right_eq : splitChild? row30328Orientation.signs box30328_25_gram548_left 0 0 0 5 (163226658534249) true = box30328_25_gram549_right := by decide +kernel

theorem box30328_25_gram550_run : box30328_25_gram549_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram549_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram549_left

def box30328_25_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram549_left 0 0 0 7 (163226658534249) false).map Grid.toRows)
def box30328_25_gram550_left : Option (Grid 12) := box30328_25_gram550_leftRows.map Grid.ofRows
theorem box30328_25_gram550_left_eq : splitChild? row30328Orientation.signs box30328_25_gram549_left 0 0 0 7 (163226658534249) false = box30328_25_gram550_left := by decide +kernel

def box30328_25_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram549_left 0 0 0 7 (163226658534249) true).map Grid.toRows)
def box30328_25_gram550_right : Option (Grid 12) := box30328_25_gram550_rightRows.map Grid.ofRows
theorem box30328_25_gram550_right_eq : splitChild? row30328Orientation.signs box30328_25_gram549_left 0 0 0 7 (163226658534249) true = box30328_25_gram550_right := by decide +kernel

theorem box30328_25_gram551_run : box30328_25_gram550_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram550_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram550_left

def box30328_25_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram550_left 0 0 5 7 (-167574922948755) false).map Grid.toRows)
def box30328_25_gram551_left : Option (Grid 12) := box30328_25_gram551_leftRows.map Grid.ofRows
theorem box30328_25_gram551_left_eq : splitChild? row30328Orientation.signs box30328_25_gram550_left 0 0 5 7 (-167574922948755) false = box30328_25_gram551_left := by decide +kernel

def box30328_25_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram550_left 0 0 5 7 (-167574922948755) true).map Grid.toRows)
def box30328_25_gram551_right : Option (Grid 12) := box30328_25_gram551_rightRows.map Grid.ofRows
theorem box30328_25_gram551_right_eq : splitChild? row30328Orientation.signs box30328_25_gram550_left 0 0 5 7 (-167574922948755) true = box30328_25_gram551_right := by decide +kernel

def box30328_25_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram551_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_25_gram565_run0 : Option (Grid 12) := box30328_25_gram565_run0Rows.map Grid.ofRows
theorem box30328_25_gram565_run0_eq : (box30328_25_gram551_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_25_gram565_run0 := by decide +kernel

theorem box30328_25_gram565_run : box30328_25_gram551_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_25_gram565_run0 :=
  box30328_25_gram565_run0_eq

def box30328_25_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram565_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
def box30328_25_gram565_left : Option (Grid 12) := box30328_25_gram565_leftRows.map Grid.ofRows
theorem box30328_25_gram565_left_eq : splitChild? row30328Orientation.signs box30328_25_gram565_run0 0 0 0 5 (140544712837054) false = box30328_25_gram565_left := by decide +kernel

def box30328_25_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram565_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
def box30328_25_gram565_right : Option (Grid 12) := box30328_25_gram565_rightRows.map Grid.ofRows
theorem box30328_25_gram565_right_eq : splitChild? row30328Orientation.signs box30328_25_gram565_run0 0 0 0 5 (140544712837054) true = box30328_25_gram565_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
