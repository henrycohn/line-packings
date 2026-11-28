module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_23_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208036396068240, 208221114021707)))).map Grid.toRows)
def box30328_23_start : Option (Grid 12) := box30328_23_startRows.map Grid.ofRows
theorem box30328_23_start_eq : (some (angleStart row30328Pattern row30328Cuts (208036396068240, 208221114021707))) = box30328_23_start := by decide +kernel

def box30328_23_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_23_gram0_run0 : Option (Grid 12) := box30328_23_gram0_run0Rows.map Grid.ofRows
theorem box30328_23_gram0_run0_eq : (box30328_23_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_23_gram0_run0 := by decide +kernel

theorem box30328_23_gram0_run : box30328_23_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_23_gram0_run0 :=
  box30328_23_gram0_run0_eq

def box30328_23_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram0_run0 0 0 0 5 (117131468762084) false).map Grid.toRows)
def box30328_23_gram0_left : Option (Grid 12) := box30328_23_gram0_leftRows.map Grid.ofRows
theorem box30328_23_gram0_left_eq : splitChild? row30328Orientation.signs box30328_23_gram0_run0 0 0 0 5 (117131468762084) false = box30328_23_gram0_left := by decide +kernel

def box30328_23_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram0_run0 0 0 0 5 (117131468762084) true).map Grid.toRows)
def box30328_23_gram0_right : Option (Grid 12) := box30328_23_gram0_rightRows.map Grid.ofRows
theorem box30328_23_gram0_right_eq : splitChild? row30328Orientation.signs box30328_23_gram0_run0 0 0 0 5 (117131468762084) true = box30328_23_gram0_right := by decide +kernel

theorem box30328_23_gram1_run : box30328_23_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram0_left

def box30328_23_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram0_left 0 0 0 7 (117131468762084) false).map Grid.toRows)
def box30328_23_gram1_left : Option (Grid 12) := box30328_23_gram1_leftRows.map Grid.ofRows
theorem box30328_23_gram1_left_eq : splitChild? row30328Orientation.signs box30328_23_gram0_left 0 0 0 7 (117131468762084) false = box30328_23_gram1_left := by decide +kernel

def box30328_23_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram0_left 0 0 0 7 (117131468762084) true).map Grid.toRows)
def box30328_23_gram1_right : Option (Grid 12) := box30328_23_gram1_rightRows.map Grid.ofRows
theorem box30328_23_gram1_right_eq : splitChild? row30328Orientation.signs box30328_23_gram0_left 0 0 0 7 (117131468762084) true = box30328_23_gram1_right := by decide +kernel

theorem box30328_23_gram2_run : box30328_23_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram1_left

def box30328_23_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram1_left 0 0 5 7 (-125162192955141) false).map Grid.toRows)
def box30328_23_gram2_left : Option (Grid 12) := box30328_23_gram2_leftRows.map Grid.ofRows
theorem box30328_23_gram2_left_eq : splitChild? row30328Orientation.signs box30328_23_gram1_left 0 0 5 7 (-125162192955141) false = box30328_23_gram2_left := by decide +kernel

def box30328_23_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram1_left 0 0 5 7 (-125162192955141) true).map Grid.toRows)
def box30328_23_gram2_right : Option (Grid 12) := box30328_23_gram2_rightRows.map Grid.ofRows
theorem box30328_23_gram2_right_eq : splitChild? row30328Orientation.signs box30328_23_gram1_left 0 0 5 7 (-125162192955141) true = box30328_23_gram2_right := by decide +kernel

theorem box30328_23_gram3_run : box30328_23_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram2_left

def box30328_23_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram2_left 0 0 0 5 (71586646132273) false).map Grid.toRows)
def box30328_23_gram3_left : Option (Grid 12) := box30328_23_gram3_leftRows.map Grid.ofRows
theorem box30328_23_gram3_left_eq : splitChild? row30328Orientation.signs box30328_23_gram2_left 0 0 0 5 (71586646132273) false = box30328_23_gram3_left := by decide +kernel

def box30328_23_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram2_left 0 0 0 5 (71586646132273) true).map Grid.toRows)
def box30328_23_gram3_right : Option (Grid 12) := box30328_23_gram3_rightRows.map Grid.ofRows
theorem box30328_23_gram3_right_eq : splitChild? row30328Orientation.signs box30328_23_gram2_left 0 0 0 5 (71586646132273) true = box30328_23_gram3_right := by decide +kernel

def box30328_23_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_23_gram5_run0 : Option (Grid 12) := box30328_23_gram5_run0Rows.map Grid.ofRows
theorem box30328_23_gram5_run0_eq : (box30328_23_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram5_run0 := by decide +kernel

theorem box30328_23_gram5_run : box30328_23_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram5_run0 :=
  box30328_23_gram5_run0_eq

def box30328_23_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram5_run0 0 0 0 7 (71586646132273) false).map Grid.toRows)
def box30328_23_gram5_left : Option (Grid 12) := box30328_23_gram5_leftRows.map Grid.ofRows
theorem box30328_23_gram5_left_eq : splitChild? row30328Orientation.signs box30328_23_gram5_run0 0 0 0 7 (71586646132273) false = box30328_23_gram5_left := by decide +kernel

def box30328_23_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram5_run0 0 0 0 7 (71586646132273) true).map Grid.toRows)
def box30328_23_gram5_right : Option (Grid 12) := box30328_23_gram5_rightRows.map Grid.ofRows
theorem box30328_23_gram5_right_eq : splitChild? row30328Orientation.signs box30328_23_gram5_run0 0 0 0 7 (71586646132273) true = box30328_23_gram5_right := by decide +kernel

def box30328_23_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_23_gram11_run0 : Option (Grid 12) := box30328_23_gram11_run0Rows.map Grid.ofRows
theorem box30328_23_gram11_run0_eq : (box30328_23_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_23_gram11_run0 := by decide +kernel

theorem box30328_23_gram11_run : box30328_23_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_23_gram11_run0 :=
  box30328_23_gram11_run0_eq

def box30328_23_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram11_run0 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram11_left : Option (Grid 12) := box30328_23_gram11_leftRows.map Grid.ofRows
theorem box30328_23_gram11_left_eq : splitChild? row30328Orientation.signs box30328_23_gram11_run0 0 0 5 7 (-166691653488424) false = box30328_23_gram11_left := by decide +kernel

def box30328_23_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram11_run0 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram11_right : Option (Grid 12) := box30328_23_gram11_rightRows.map Grid.ofRows
theorem box30328_23_gram11_right_eq : splitChild? row30328Orientation.signs box30328_23_gram11_run0 0 0 5 7 (-166691653488424) true = box30328_23_gram11_right := by decide +kernel

def box30328_23_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram11_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_23_gram12_run0 : Option (Grid 12) := box30328_23_gram12_run0Rows.map Grid.ofRows
theorem box30328_23_gram12_run0_eq : (box30328_23_gram11_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_23_gram12_run0 := by decide +kernel

theorem box30328_23_gram12_run : box30328_23_gram11_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_23_gram12_run0 :=
  box30328_23_gram12_run0_eq

def box30328_23_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram12_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
def box30328_23_gram12_left : Option (Grid 12) := box30328_23_gram12_leftRows.map Grid.ofRows
theorem box30328_23_gram12_left_eq : splitChild? row30328Orientation.signs box30328_23_gram12_run0 0 0 0 5 (94359057447178) false = box30328_23_gram12_left := by decide +kernel

def box30328_23_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram12_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
def box30328_23_gram12_right : Option (Grid 12) := box30328_23_gram12_rightRows.map Grid.ofRows
theorem box30328_23_gram12_right_eq : splitChild? row30328Orientation.signs box30328_23_gram12_run0 0 0 0 5 (94359057447178) true = box30328_23_gram12_right := by decide +kernel

def box30328_23_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram12_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_23_gram28_run0 : Option (Grid 12) := box30328_23_gram28_run0Rows.map Grid.ofRows
theorem box30328_23_gram28_run0_eq : (box30328_23_gram12_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram28_run0 := by decide +kernel

theorem box30328_23_gram28_run : box30328_23_gram12_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram28_run0 :=
  box30328_23_gram28_run0_eq

def box30328_23_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram28_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
def box30328_23_gram28_left : Option (Grid 12) := box30328_23_gram28_leftRows.map Grid.ofRows
theorem box30328_23_gram28_left_eq : splitChild? row30328Orientation.signs box30328_23_gram28_run0 0 0 0 7 (94359057447178) false = box30328_23_gram28_left := by decide +kernel

def box30328_23_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram28_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
def box30328_23_gram28_right : Option (Grid 12) := box30328_23_gram28_rightRows.map Grid.ofRows
theorem box30328_23_gram28_right_eq : splitChild? row30328Orientation.signs box30328_23_gram28_run0 0 0 0 7 (94359057447178) true = box30328_23_gram28_right := by decide +kernel

def box30328_23_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_23_gram83_run0 : Option (Grid 12) := box30328_23_gram83_run0Rows.map Grid.ofRows
theorem box30328_23_gram83_run0_eq : (box30328_23_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_23_gram83_run0 := by decide +kernel

theorem box30328_23_gram83_run : box30328_23_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_23_gram83_run0 :=
  box30328_23_gram83_run0_eq

def box30328_23_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram83_run0 0 0 5 7 (-125162192955141) false).map Grid.toRows)
def box30328_23_gram83_left : Option (Grid 12) := box30328_23_gram83_leftRows.map Grid.ofRows
theorem box30328_23_gram83_left_eq : splitChild? row30328Orientation.signs box30328_23_gram83_run0 0 0 5 7 (-125162192955141) false = box30328_23_gram83_left := by decide +kernel

def box30328_23_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram83_run0 0 0 5 7 (-125162192955141) true).map Grid.toRows)
def box30328_23_gram83_right : Option (Grid 12) := box30328_23_gram83_rightRows.map Grid.ofRows
theorem box30328_23_gram83_right_eq : splitChild? row30328Orientation.signs box30328_23_gram83_run0 0 0 5 7 (-125162192955141) true = box30328_23_gram83_right := by decide +kernel

theorem box30328_23_gram84_run : box30328_23_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram83_left

def box30328_23_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram83_left 0 0 0 7 (162676291391895) false).map Grid.toRows)
def box30328_23_gram84_left : Option (Grid 12) := box30328_23_gram84_leftRows.map Grid.ofRows
theorem box30328_23_gram84_left_eq : splitChild? row30328Orientation.signs box30328_23_gram83_left 0 0 0 7 (162676291391895) false = box30328_23_gram84_left := by decide +kernel

def box30328_23_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram83_left 0 0 0 7 (162676291391895) true).map Grid.toRows)
def box30328_23_gram84_right : Option (Grid 12) := box30328_23_gram84_rightRows.map Grid.ofRows
theorem box30328_23_gram84_right_eq : splitChild? row30328Orientation.signs box30328_23_gram83_left 0 0 0 7 (162676291391895) true = box30328_23_gram84_right := by decide +kernel

def box30328_23_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram84_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_23_gram85_run0 : Option (Grid 12) := box30328_23_gram85_run0Rows.map Grid.ofRows
theorem box30328_23_gram85_run0_eq : (box30328_23_gram84_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_23_gram85_run0 := by decide +kernel

theorem box30328_23_gram85_run : box30328_23_gram84_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_23_gram85_run0 :=
  box30328_23_gram85_run0_eq

def box30328_23_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram85_run0 0 0 0 5 (71586646132273) false).map Grid.toRows)
def box30328_23_gram85_left : Option (Grid 12) := box30328_23_gram85_leftRows.map Grid.ofRows
theorem box30328_23_gram85_left_eq : splitChild? row30328Orientation.signs box30328_23_gram85_run0 0 0 0 5 (71586646132273) false = box30328_23_gram85_left := by decide +kernel

def box30328_23_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram85_run0 0 0 0 5 (71586646132273) true).map Grid.toRows)
def box30328_23_gram85_right : Option (Grid 12) := box30328_23_gram85_rightRows.map Grid.ofRows
theorem box30328_23_gram85_right_eq : splitChild? row30328Orientation.signs box30328_23_gram85_run0 0 0 0 5 (71586646132273) true = box30328_23_gram85_right := by decide +kernel

theorem box30328_23_gram87_run : box30328_23_gram85_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram85_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram85_right

def box30328_23_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram85_right 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram87_left : Option (Grid 12) := box30328_23_gram87_leftRows.map Grid.ofRows
theorem box30328_23_gram87_left_eq : splitChild? row30328Orientation.signs box30328_23_gram85_right 0 0 5 7 (-166691653488424) false = box30328_23_gram87_left := by decide +kernel

def box30328_23_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram85_right 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram87_right : Option (Grid 12) := box30328_23_gram87_rightRows.map Grid.ofRows
theorem box30328_23_gram87_right_eq : splitChild? row30328Orientation.signs box30328_23_gram85_right 0 0 5 7 (-166691653488424) true = box30328_23_gram87_right := by decide +kernel

def box30328_23_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_23_gram150_run0 : Option (Grid 12) := box30328_23_gram150_run0Rows.map Grid.ofRows
theorem box30328_23_gram150_run0_eq : (box30328_23_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_23_gram150_run0 := by decide +kernel

theorem box30328_23_gram150_run : box30328_23_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_23_gram150_run0 :=
  box30328_23_gram150_run0_eq

def box30328_23_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram150_run0 0 0 0 7 (117131468762084) false).map Grid.toRows)
def box30328_23_gram150_left : Option (Grid 12) := box30328_23_gram150_leftRows.map Grid.ofRows
theorem box30328_23_gram150_left_eq : splitChild? row30328Orientation.signs box30328_23_gram150_run0 0 0 0 7 (117131468762084) false = box30328_23_gram150_left := by decide +kernel

def box30328_23_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram150_run0 0 0 0 7 (117131468762084) true).map Grid.toRows)
def box30328_23_gram150_right : Option (Grid 12) := box30328_23_gram150_rightRows.map Grid.ofRows
theorem box30328_23_gram150_right_eq : splitChild? row30328Orientation.signs box30328_23_gram150_run0 0 0 0 7 (117131468762084) true = box30328_23_gram150_right := by decide +kernel

theorem box30328_23_gram151_run : box30328_23_gram150_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram150_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram150_left

def box30328_23_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram150_left 0 0 5 7 (-125162192955141) false).map Grid.toRows)
def box30328_23_gram151_left : Option (Grid 12) := box30328_23_gram151_leftRows.map Grid.ofRows
theorem box30328_23_gram151_left_eq : splitChild? row30328Orientation.signs box30328_23_gram150_left 0 0 5 7 (-125162192955141) false = box30328_23_gram151_left := by decide +kernel

def box30328_23_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram150_left 0 0 5 7 (-125162192955141) true).map Grid.toRows)
def box30328_23_gram151_right : Option (Grid 12) := box30328_23_gram151_rightRows.map Grid.ofRows
theorem box30328_23_gram151_right_eq : splitChild? row30328Orientation.signs box30328_23_gram150_left 0 0 5 7 (-125162192955141) true = box30328_23_gram151_right := by decide +kernel

theorem box30328_23_gram152_run : box30328_23_gram151_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram151_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram151_left

def box30328_23_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram151_left 0 0 0 5 (162676291391895) false).map Grid.toRows)
def box30328_23_gram152_left : Option (Grid 12) := box30328_23_gram152_leftRows.map Grid.ofRows
theorem box30328_23_gram152_left_eq : splitChild? row30328Orientation.signs box30328_23_gram151_left 0 0 0 5 (162676291391895) false = box30328_23_gram152_left := by decide +kernel

def box30328_23_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram151_left 0 0 0 5 (162676291391895) true).map Grid.toRows)
def box30328_23_gram152_right : Option (Grid 12) := box30328_23_gram152_rightRows.map Grid.ofRows
theorem box30328_23_gram152_right_eq : splitChild? row30328Orientation.signs box30328_23_gram151_left 0 0 0 5 (162676291391895) true = box30328_23_gram152_right := by decide +kernel

theorem box30328_23_gram153_run : box30328_23_gram152_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram152_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram152_left

def box30328_23_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram152_left 0 0 0 7 (71586646132273) false).map Grid.toRows)
def box30328_23_gram153_left : Option (Grid 12) := box30328_23_gram153_leftRows.map Grid.ofRows
theorem box30328_23_gram153_left_eq : splitChild? row30328Orientation.signs box30328_23_gram152_left 0 0 0 7 (71586646132273) false = box30328_23_gram153_left := by decide +kernel

def box30328_23_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram152_left 0 0 0 7 (71586646132273) true).map Grid.toRows)
def box30328_23_gram153_right : Option (Grid 12) := box30328_23_gram153_rightRows.map Grid.ofRows
theorem box30328_23_gram153_right_eq : splitChild? row30328Orientation.signs box30328_23_gram152_left 0 0 0 7 (71586646132273) true = box30328_23_gram153_right := by decide +kernel

theorem box30328_23_gram183_run : box30328_23_gram153_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram153_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram153_right

def box30328_23_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram153_right 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram183_left : Option (Grid 12) := box30328_23_gram183_leftRows.map Grid.ofRows
theorem box30328_23_gram183_left_eq : splitChild? row30328Orientation.signs box30328_23_gram153_right 0 0 5 7 (-166691653488424) false = box30328_23_gram183_left := by decide +kernel

def box30328_23_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram153_right 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram183_right : Option (Grid 12) := box30328_23_gram183_rightRows.map Grid.ofRows
theorem box30328_23_gram183_right_eq : splitChild? row30328Orientation.signs box30328_23_gram153_right 0 0 5 7 (-166691653488424) true = box30328_23_gram183_right := by decide +kernel

def box30328_23_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram183_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_23_gram184_run0 : Option (Grid 12) := box30328_23_gram184_run0Rows.map Grid.ofRows
theorem box30328_23_gram184_run0_eq : (box30328_23_gram183_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_23_gram184_run0 := by decide +kernel

theorem box30328_23_gram184_run : box30328_23_gram183_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_23_gram184_run0 :=
  box30328_23_gram184_run0_eq

def box30328_23_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram184_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
def box30328_23_gram184_left : Option (Grid 12) := box30328_23_gram184_leftRows.map Grid.ofRows
theorem box30328_23_gram184_left_eq : splitChild? row30328Orientation.signs box30328_23_gram184_run0 0 0 0 5 (139903880076989) false = box30328_23_gram184_left := by decide +kernel

def box30328_23_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram184_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
def box30328_23_gram184_right : Option (Grid 12) := box30328_23_gram184_rightRows.map Grid.ofRows
theorem box30328_23_gram184_right_eq : splitChild? row30328Orientation.signs box30328_23_gram184_run0 0 0 0 5 (139903880076989) true = box30328_23_gram184_right := by decide +kernel

def box30328_23_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram184_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
def box30328_23_gram185_run0 : Option (Grid 12) := box30328_23_gram185_run0Rows.map Grid.ofRows
theorem box30328_23_gram185_run0_eq : (box30328_23_gram184_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_23_gram185_run0 := by decide +kernel

theorem box30328_23_gram185_run : box30328_23_gram184_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_23_gram185_run0 :=
  box30328_23_gram185_run0_eq

def box30328_23_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram185_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
def box30328_23_gram185_left : Option (Grid 12) := box30328_23_gram185_leftRows.map Grid.ofRows
theorem box30328_23_gram185_left_eq : splitChild? row30328Orientation.signs box30328_23_gram185_run0 0 0 0 7 (94359057447178) false = box30328_23_gram185_left := by decide +kernel

def box30328_23_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram185_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
def box30328_23_gram185_right : Option (Grid 12) := box30328_23_gram185_rightRows.map Grid.ofRows
theorem box30328_23_gram185_right_eq : splitChild? row30328Orientation.signs box30328_23_gram185_run0 0 0 0 7 (94359057447178) true = box30328_23_gram185_right := by decide +kernel

theorem box30328_23_gram186_run : box30328_23_gram185_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram185_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram185_left

def box30328_23_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram185_left 0 0 5 7 (-187456383755066) false).map Grid.toRows)
def box30328_23_gram186_left : Option (Grid 12) := box30328_23_gram186_leftRows.map Grid.ofRows
theorem box30328_23_gram186_left_eq : splitChild? row30328Orientation.signs box30328_23_gram185_left 0 0 5 7 (-187456383755066) false = box30328_23_gram186_left := by decide +kernel

def box30328_23_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram185_left 0 0 5 7 (-187456383755066) true).map Grid.toRows)
def box30328_23_gram186_right : Option (Grid 12) := box30328_23_gram186_rightRows.map Grid.ofRows
theorem box30328_23_gram186_right_eq : splitChild? row30328Orientation.signs box30328_23_gram185_left 0 0 5 7 (-187456383755066) true = box30328_23_gram186_right := by decide +kernel

def box30328_23_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram185_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_23_gram205_run0 : Option (Grid 12) := box30328_23_gram205_run0Rows.map Grid.ofRows
theorem box30328_23_gram205_run0_eq : (box30328_23_gram185_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_23_gram205_run0 := by decide +kernel

theorem box30328_23_gram205_run : box30328_23_gram185_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_23_gram205_run0 :=
  box30328_23_gram205_run0_eq

def box30328_23_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram205_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
def box30328_23_gram205_left : Option (Grid 12) := box30328_23_gram205_leftRows.map Grid.ofRows
theorem box30328_23_gram205_left_eq : splitChild? row30328Orientation.signs box30328_23_gram205_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram205_left := by decide +kernel

def box30328_23_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram205_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
def box30328_23_gram205_right : Option (Grid 12) := box30328_23_gram205_rightRows.map Grid.ofRows
theorem box30328_23_gram205_right_eq : splitChild? row30328Orientation.signs box30328_23_gram205_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram205_right := by decide +kernel

def box30328_23_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram183_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_23_gram267_run0 : Option (Grid 12) := box30328_23_gram267_run0Rows.map Grid.ofRows
theorem box30328_23_gram267_run0_eq : (box30328_23_gram183_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_23_gram267_run0 := by decide +kernel

theorem box30328_23_gram267_run : box30328_23_gram183_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_23_gram267_run0 :=
  box30328_23_gram267_run0_eq

def box30328_23_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram267_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
def box30328_23_gram267_left : Option (Grid 12) := box30328_23_gram267_leftRows.map Grid.ofRows
theorem box30328_23_gram267_left_eq : splitChild? row30328Orientation.signs box30328_23_gram267_run0 0 0 0 5 (139903880076989) false = box30328_23_gram267_left := by decide +kernel

def box30328_23_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram267_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
def box30328_23_gram267_right : Option (Grid 12) := box30328_23_gram267_rightRows.map Grid.ofRows
theorem box30328_23_gram267_right_eq : splitChild? row30328Orientation.signs box30328_23_gram267_run0 0 0 0 5 (139903880076989) true = box30328_23_gram267_right := by decide +kernel

def box30328_23_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram267_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_23_gram281_run0 : Option (Grid 12) := box30328_23_gram281_run0Rows.map Grid.ofRows
theorem box30328_23_gram281_run0_eq : (box30328_23_gram267_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram281_run0 := by decide +kernel

theorem box30328_23_gram281_run : box30328_23_gram267_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram281_run0 :=
  box30328_23_gram281_run0_eq

def box30328_23_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram281_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
def box30328_23_gram281_left : Option (Grid 12) := box30328_23_gram281_leftRows.map Grid.ofRows
theorem box30328_23_gram281_left_eq : splitChild? row30328Orientation.signs box30328_23_gram281_run0 0 0 0 7 (94359057447178) false = box30328_23_gram281_left := by decide +kernel

def box30328_23_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram281_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
def box30328_23_gram281_right : Option (Grid 12) := box30328_23_gram281_rightRows.map Grid.ofRows
theorem box30328_23_gram281_right_eq : splitChild? row30328Orientation.signs box30328_23_gram281_run0 0 0 0 7 (94359057447178) true = box30328_23_gram281_right := by decide +kernel

theorem box30328_23_gram306_run : box30328_23_gram152_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram152_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram152_right

def box30328_23_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram152_right 0 0 0 7 (71586646132273) false).map Grid.toRows)
def box30328_23_gram306_left : Option (Grid 12) := box30328_23_gram306_leftRows.map Grid.ofRows
theorem box30328_23_gram306_left_eq : splitChild? row30328Orientation.signs box30328_23_gram152_right 0 0 0 7 (71586646132273) false = box30328_23_gram306_left := by decide +kernel

def box30328_23_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram152_right 0 0 0 7 (71586646132273) true).map Grid.toRows)
def box30328_23_gram306_right : Option (Grid 12) := box30328_23_gram306_rightRows.map Grid.ofRows
theorem box30328_23_gram306_right_eq : splitChild? row30328Orientation.signs box30328_23_gram152_right 0 0 0 7 (71586646132273) true = box30328_23_gram306_right := by decide +kernel

theorem box30328_23_gram307_run : box30328_23_gram306_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram306_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram306_left

def box30328_23_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram306_left 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram307_left : Option (Grid 12) := box30328_23_gram307_leftRows.map Grid.ofRows
theorem box30328_23_gram307_left_eq : splitChild? row30328Orientation.signs box30328_23_gram306_left 0 0 5 7 (-166691653488424) false = box30328_23_gram307_left := by decide +kernel

def box30328_23_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram306_left 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram307_right : Option (Grid 12) := box30328_23_gram307_rightRows.map Grid.ofRows
theorem box30328_23_gram307_right_eq : splitChild? row30328Orientation.signs box30328_23_gram306_left 0 0 5 7 (-166691653488424) true = box30328_23_gram307_right := by decide +kernel

def box30328_23_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram307_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_23_gram308_run0 : Option (Grid 12) := box30328_23_gram308_run0Rows.map Grid.ofRows
theorem box30328_23_gram308_run0_eq : (box30328_23_gram307_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_23_gram308_run0 := by decide +kernel

theorem box30328_23_gram308_run : box30328_23_gram307_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_23_gram308_run0 :=
  box30328_23_gram308_run0_eq

def box30328_23_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram308_run0 0 0 0 5 (185448702706801) false).map Grid.toRows)
def box30328_23_gram308_left : Option (Grid 12) := box30328_23_gram308_leftRows.map Grid.ofRows
theorem box30328_23_gram308_left_eq : splitChild? row30328Orientation.signs box30328_23_gram308_run0 0 0 0 5 (185448702706801) false = box30328_23_gram308_left := by decide +kernel

def box30328_23_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram308_run0 0 0 0 5 (185448702706801) true).map Grid.toRows)
def box30328_23_gram308_right : Option (Grid 12) := box30328_23_gram308_rightRows.map Grid.ofRows
theorem box30328_23_gram308_right_eq : splitChild? row30328Orientation.signs box30328_23_gram308_run0 0 0 0 5 (185448702706801) true = box30328_23_gram308_right := by decide +kernel

def box30328_23_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram308_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150))).map Grid.toRows)
def box30328_23_gram309_run0 : Option (Grid 12) := box30328_23_gram309_run0Rows.map Grid.ofRows
theorem box30328_23_gram309_run0_eq : (box30328_23_gram308_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150)) = box30328_23_gram309_run0 := by decide +kernel

theorem box30328_23_gram309_run : box30328_23_gram308_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150) = box30328_23_gram309_run0 :=
  box30328_23_gram309_run0_eq

def box30328_23_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram309_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
def box30328_23_gram309_left : Option (Grid 12) := box30328_23_gram309_leftRows.map Grid.ofRows
theorem box30328_23_gram309_left_eq : splitChild? row30328Orientation.signs box30328_23_gram309_run0 0 0 0 7 (48814234817367) false = box30328_23_gram309_left := by decide +kernel

def box30328_23_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram309_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
def box30328_23_gram309_right : Option (Grid 12) := box30328_23_gram309_rightRows.map Grid.ofRows
theorem box30328_23_gram309_right_eq : splitChild? row30328Orientation.signs box30328_23_gram309_run0 0 0 0 7 (48814234817367) true = box30328_23_gram309_right := by decide +kernel

theorem box30328_23_gram341_run : box30328_23_gram307_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram307_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram307_right

def box30328_23_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram307_right 0 0 0 5 (185448702706801) false).map Grid.toRows)
def box30328_23_gram341_left : Option (Grid 12) := box30328_23_gram341_leftRows.map Grid.ofRows
theorem box30328_23_gram341_left_eq : splitChild? row30328Orientation.signs box30328_23_gram307_right 0 0 0 5 (185448702706801) false = box30328_23_gram341_left := by decide +kernel

def box30328_23_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram307_right 0 0 0 5 (185448702706801) true).map Grid.toRows)
def box30328_23_gram341_right : Option (Grid 12) := box30328_23_gram341_rightRows.map Grid.ofRows
theorem box30328_23_gram341_right_eq : splitChild? row30328Orientation.signs box30328_23_gram307_right 0 0 0 5 (185448702706801) true = box30328_23_gram341_right := by decide +kernel

def box30328_23_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram341_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_23_gram351_run0 : Option (Grid 12) := box30328_23_gram351_run0Rows.map Grid.ofRows
theorem box30328_23_gram351_run0_eq : (box30328_23_gram341_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_23_gram351_run0 := by decide +kernel

theorem box30328_23_gram351_run : box30328_23_gram341_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_23_gram351_run0 :=
  box30328_23_gram351_run0_eq

def box30328_23_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
def box30328_23_gram351_left : Option (Grid 12) := box30328_23_gram351_leftRows.map Grid.ofRows
theorem box30328_23_gram351_left_eq : splitChild? row30328Orientation.signs box30328_23_gram351_run0 0 0 0 7 (48814234817367) false = box30328_23_gram351_left := by decide +kernel

def box30328_23_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
def box30328_23_gram351_right : Option (Grid 12) := box30328_23_gram351_rightRows.map Grid.ofRows
theorem box30328_23_gram351_right_eq : splitChild? row30328Orientation.signs box30328_23_gram351_run0 0 0 0 7 (48814234817367) true = box30328_23_gram351_right := by decide +kernel

theorem box30328_23_gram359_run : box30328_23_gram351_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram351_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram351_right

def box30328_23_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_right 0 0 5 7 (-145926923221783) false).map Grid.toRows)
def box30328_23_gram359_left : Option (Grid 12) := box30328_23_gram359_leftRows.map Grid.ofRows
theorem box30328_23_gram359_left_eq : splitChild? row30328Orientation.signs box30328_23_gram351_right 0 0 5 7 (-145926923221783) false = box30328_23_gram359_left := by decide +kernel

def box30328_23_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram351_right 0 0 5 7 (-145926923221783) true).map Grid.toRows)
def box30328_23_gram359_right : Option (Grid 12) := box30328_23_gram359_rightRows.map Grid.ofRows
theorem box30328_23_gram359_right_eq : splitChild? row30328Orientation.signs box30328_23_gram351_right 0 0 5 7 (-145926923221783) true = box30328_23_gram359_right := by decide +kernel

def box30328_23_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram306_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_23_gram378_run0 : Option (Grid 12) := box30328_23_gram378_run0Rows.map Grid.ofRows
theorem box30328_23_gram378_run0_eq : (box30328_23_gram306_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_23_gram378_run0 := by decide +kernel

theorem box30328_23_gram378_run : box30328_23_gram306_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_23_gram378_run0 :=
  box30328_23_gram378_run0_eq

def box30328_23_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_run0 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram378_left : Option (Grid 12) := box30328_23_gram378_leftRows.map Grid.ofRows
theorem box30328_23_gram378_left_eq : splitChild? row30328Orientation.signs box30328_23_gram378_run0 0 0 5 7 (-166691653488424) false = box30328_23_gram378_left := by decide +kernel

def box30328_23_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_run0 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram378_right : Option (Grid 12) := box30328_23_gram378_rightRows.map Grid.ofRows
theorem box30328_23_gram378_right_eq : splitChild? row30328Orientation.signs box30328_23_gram378_run0 0 0 5 7 (-166691653488424) true = box30328_23_gram378_right := by decide +kernel

theorem box30328_23_gram392_run : box30328_23_gram378_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram378_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram378_right

def box30328_23_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_right 0 0 0 5 (185448702706801) false).map Grid.toRows)
def box30328_23_gram392_left : Option (Grid 12) := box30328_23_gram392_leftRows.map Grid.ofRows
theorem box30328_23_gram392_left_eq : splitChild? row30328Orientation.signs box30328_23_gram378_right 0 0 0 5 (185448702706801) false = box30328_23_gram392_left := by decide +kernel

def box30328_23_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_right 0 0 0 5 (185448702706801) true).map Grid.toRows)
def box30328_23_gram392_right : Option (Grid 12) := box30328_23_gram392_rightRows.map Grid.ofRows
theorem box30328_23_gram392_right_eq : splitChild? row30328Orientation.signs box30328_23_gram378_right 0 0 0 5 (185448702706801) true = box30328_23_gram392_right := by decide +kernel

theorem box30328_23_gram393_run : box30328_23_gram392_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram392_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram392_left

def box30328_23_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram392_left 0 0 0 7 (94359057447178) false).map Grid.toRows)
def box30328_23_gram393_left : Option (Grid 12) := box30328_23_gram393_leftRows.map Grid.ofRows
theorem box30328_23_gram393_left_eq : splitChild? row30328Orientation.signs box30328_23_gram392_left 0 0 0 7 (94359057447178) false = box30328_23_gram393_left := by decide +kernel

def box30328_23_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram392_left 0 0 0 7 (94359057447178) true).map Grid.toRows)
def box30328_23_gram393_right : Option (Grid 12) := box30328_23_gram393_rightRows.map Grid.ofRows
theorem box30328_23_gram393_right_eq : splitChild? row30328Orientation.signs box30328_23_gram392_left 0 0 0 7 (94359057447178) true = box30328_23_gram393_right := by decide +kernel

theorem box30328_23_gram432_run : box30328_23_gram392_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram392_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram392_right

def box30328_23_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram392_right 0 0 0 7 (94359057447178) false).map Grid.toRows)
def box30328_23_gram432_left : Option (Grid 12) := box30328_23_gram432_leftRows.map Grid.ofRows
theorem box30328_23_gram432_left_eq : splitChild? row30328Orientation.signs box30328_23_gram392_right 0 0 0 7 (94359057447178) false = box30328_23_gram432_left := by decide +kernel

def box30328_23_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram392_right 0 0 0 7 (94359057447178) true).map Grid.toRows)
def box30328_23_gram432_right : Option (Grid 12) := box30328_23_gram432_rightRows.map Grid.ofRows
theorem box30328_23_gram432_right_eq : splitChild? row30328Orientation.signs box30328_23_gram392_right 0 0 0 7 (94359057447178) true = box30328_23_gram432_right := by decide +kernel

theorem box30328_23_gram433_run : box30328_23_gram432_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram432_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram432_left

def box30328_23_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram432_left 0 0 5 7 (-145926923221783) false).map Grid.toRows)
def box30328_23_gram433_left : Option (Grid 12) := box30328_23_gram433_leftRows.map Grid.ofRows
theorem box30328_23_gram433_left_eq : splitChild? row30328Orientation.signs box30328_23_gram432_left 0 0 5 7 (-145926923221783) false = box30328_23_gram433_left := by decide +kernel

def box30328_23_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram432_left 0 0 5 7 (-145926923221783) true).map Grid.toRows)
def box30328_23_gram433_right : Option (Grid 12) := box30328_23_gram433_rightRows.map Grid.ofRows
theorem box30328_23_gram433_right_eq : splitChild? row30328Orientation.signs box30328_23_gram432_left 0 0 5 7 (-145926923221783) true = box30328_23_gram433_right := by decide +kernel

def box30328_23_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram151_right.bind (run row30328Orientation.signs 2 0x65b765a7))).map Grid.toRows)
def box30328_23_gram459_run0 : Option (Grid 12) := box30328_23_gram459_run0Rows.map Grid.ofRows
theorem box30328_23_gram459_run0_eq : (box30328_23_gram151_right.bind (run row30328Orientation.signs 2 0x65b765a7)) = box30328_23_gram459_run0 := by decide +kernel

theorem box30328_23_gram459_run : box30328_23_gram151_right.bind (run row30328Orientation.signs 2 0x65b765a7) = box30328_23_gram459_run0 :=
  box30328_23_gram459_run0_eq

def box30328_23_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram459_run0 0 0 0 5 (162676291391895) false).map Grid.toRows)
def box30328_23_gram459_left : Option (Grid 12) := box30328_23_gram459_leftRows.map Grid.ofRows
theorem box30328_23_gram459_left_eq : splitChild? row30328Orientation.signs box30328_23_gram459_run0 0 0 0 5 (162676291391895) false = box30328_23_gram459_left := by decide +kernel

def box30328_23_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram459_run0 0 0 0 5 (162676291391895) true).map Grid.toRows)
def box30328_23_gram459_right : Option (Grid 12) := box30328_23_gram459_rightRows.map Grid.ofRows
theorem box30328_23_gram459_right_eq : splitChild? row30328Orientation.signs box30328_23_gram459_run0 0 0 0 5 (162676291391895) true = box30328_23_gram459_right := by decide +kernel

def box30328_23_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram150_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_23_gram504_run0 : Option (Grid 12) := box30328_23_gram504_run0Rows.map Grid.ofRows
theorem box30328_23_gram504_run0_eq : (box30328_23_gram150_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230)) = box30328_23_gram504_run0 := by decide +kernel

theorem box30328_23_gram504_run : box30328_23_gram150_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230) = box30328_23_gram504_run0 :=
  box30328_23_gram504_run0_eq

def box30328_23_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram504_run0 0 0 5 7 (-125162192955141) false).map Grid.toRows)
def box30328_23_gram504_left : Option (Grid 12) := box30328_23_gram504_leftRows.map Grid.ofRows
theorem box30328_23_gram504_left_eq : splitChild? row30328Orientation.signs box30328_23_gram504_run0 0 0 5 7 (-125162192955141) false = box30328_23_gram504_left := by decide +kernel

def box30328_23_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram504_run0 0 0 5 7 (-125162192955141) true).map Grid.toRows)
def box30328_23_gram504_right : Option (Grid 12) := box30328_23_gram504_rightRows.map Grid.ofRows
theorem box30328_23_gram504_right_eq : splitChild? row30328Orientation.signs box30328_23_gram504_run0 0 0 5 7 (-125162192955141) true = box30328_23_gram504_right := by decide +kernel

theorem box30328_23_gram505_run : box30328_23_gram504_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram504_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram504_left

def box30328_23_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram504_left 0 0 0 5 (162676291391895) false).map Grid.toRows)
def box30328_23_gram505_left : Option (Grid 12) := box30328_23_gram505_leftRows.map Grid.ofRows
theorem box30328_23_gram505_left_eq : splitChild? row30328Orientation.signs box30328_23_gram504_left 0 0 0 5 (162676291391895) false = box30328_23_gram505_left := by decide +kernel

def box30328_23_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram504_left 0 0 0 5 (162676291391895) true).map Grid.toRows)
def box30328_23_gram505_right : Option (Grid 12) := box30328_23_gram505_rightRows.map Grid.ofRows
theorem box30328_23_gram505_right_eq : splitChild? row30328Orientation.signs box30328_23_gram504_left 0 0 0 5 (162676291391895) true = box30328_23_gram505_right := by decide +kernel

theorem box30328_23_gram506_run : box30328_23_gram505_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram505_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram505_left

def box30328_23_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram505_left 0 0 0 7 (162676291391895) false).map Grid.toRows)
def box30328_23_gram506_left : Option (Grid 12) := box30328_23_gram506_leftRows.map Grid.ofRows
theorem box30328_23_gram506_left_eq : splitChild? row30328Orientation.signs box30328_23_gram505_left 0 0 0 7 (162676291391895) false = box30328_23_gram506_left := by decide +kernel

def box30328_23_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram505_left 0 0 0 7 (162676291391895) true).map Grid.toRows)
def box30328_23_gram506_right : Option (Grid 12) := box30328_23_gram506_rightRows.map Grid.ofRows
theorem box30328_23_gram506_right_eq : splitChild? row30328Orientation.signs box30328_23_gram505_left 0 0 0 7 (162676291391895) true = box30328_23_gram506_right := by decide +kernel

def box30328_23_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram506_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_23_gram507_run0 : Option (Grid 12) := box30328_23_gram507_run0Rows.map Grid.ofRows
theorem box30328_23_gram507_run0_eq : (box30328_23_gram506_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_23_gram507_run0 := by decide +kernel

theorem box30328_23_gram507_run : box30328_23_gram506_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_23_gram507_run0 :=
  box30328_23_gram507_run0_eq

def box30328_23_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram507_run0 0 0 5 7 (-166691653488424) false).map Grid.toRows)
def box30328_23_gram507_left : Option (Grid 12) := box30328_23_gram507_leftRows.map Grid.ofRows
theorem box30328_23_gram507_left_eq : splitChild? row30328Orientation.signs box30328_23_gram507_run0 0 0 5 7 (-166691653488424) false = box30328_23_gram507_left := by decide +kernel

def box30328_23_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram507_run0 0 0 5 7 (-166691653488424) true).map Grid.toRows)
def box30328_23_gram507_right : Option (Grid 12) := box30328_23_gram507_rightRows.map Grid.ofRows
theorem box30328_23_gram507_right_eq : splitChild? row30328Orientation.signs box30328_23_gram507_run0 0 0 5 7 (-166691653488424) true = box30328_23_gram507_right := by decide +kernel

def box30328_23_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram507_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_23_gram521_run0 : Option (Grid 12) := box30328_23_gram521_run0Rows.map Grid.ofRows
theorem box30328_23_gram521_run0_eq : (box30328_23_gram507_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_23_gram521_run0 := by decide +kernel

theorem box30328_23_gram521_run : box30328_23_gram507_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_23_gram521_run0 :=
  box30328_23_gram521_run0_eq

def box30328_23_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram521_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
def box30328_23_gram521_left : Option (Grid 12) := box30328_23_gram521_leftRows.map Grid.ofRows
theorem box30328_23_gram521_left_eq : splitChild? row30328Orientation.signs box30328_23_gram521_run0 0 0 0 5 (139903880076989) false = box30328_23_gram521_left := by decide +kernel

def box30328_23_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram521_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
def box30328_23_gram521_right : Option (Grid 12) := box30328_23_gram521_rightRows.map Grid.ofRows
theorem box30328_23_gram521_right_eq : splitChild? row30328Orientation.signs box30328_23_gram521_run0 0 0 0 5 (139903880076989) true = box30328_23_gram521_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
