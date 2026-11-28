module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_24_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208221114021707, 208405831975173)))).map Grid.toRows)
def box30328_24_start : Option (Grid 12) := box30328_24_startRows.map Grid.ofRows
theorem box30328_24_start_eq : (some (angleStart row30328Pattern row30328Cuts (208221114021707, 208405831975173))) = box30328_24_start := by decide +kernel

def box30328_24_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_24_gram0_run0 : Option (Grid 12) := box30328_24_gram0_run0Rows.map Grid.ofRows
theorem box30328_24_gram0_run0_eq : (box30328_24_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_24_gram0_run0 := by decide +kernel

theorem box30328_24_gram0_run : box30328_24_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_24_gram0_run0 :=
  box30328_24_gram0_run0_eq

def box30328_24_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram0_run0 0 0 0 5 (117496996729815) false).map Grid.toRows)
def box30328_24_gram0_left : Option (Grid 12) := box30328_24_gram0_leftRows.map Grid.ofRows
theorem box30328_24_gram0_left_eq : splitChild? row30328Orientation.signs box30328_24_gram0_run0 0 0 0 5 (117496996729815) false = box30328_24_gram0_left := by decide +kernel

def box30328_24_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram0_run0 0 0 0 5 (117496996729815) true).map Grid.toRows)
def box30328_24_gram0_right : Option (Grid 12) := box30328_24_gram0_rightRows.map Grid.ofRows
theorem box30328_24_gram0_right_eq : splitChild? row30328Orientation.signs box30328_24_gram0_run0 0 0 0 5 (117496996729815) true = box30328_24_gram0_right := by decide +kernel

theorem box30328_24_gram1_run : box30328_24_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram0_left

def box30328_24_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram0_left 0 0 0 7 (117496996729815) false).map Grid.toRows)
def box30328_24_gram1_left : Option (Grid 12) := box30328_24_gram1_leftRows.map Grid.ofRows
theorem box30328_24_gram1_left_eq : splitChild? row30328Orientation.signs box30328_24_gram0_left 0 0 0 7 (117496996729815) false = box30328_24_gram1_left := by decide +kernel

def box30328_24_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram0_left 0 0 0 7 (117496996729815) true).map Grid.toRows)
def box30328_24_gram1_right : Option (Grid 12) := box30328_24_gram1_rightRows.map Grid.ofRows
theorem box30328_24_gram1_right_eq : splitChild? row30328Orientation.signs box30328_24_gram0_left 0 0 0 7 (117496996729815) true = box30328_24_gram1_right := by decide +kernel

theorem box30328_24_gram2_run : box30328_24_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram1_left

def box30328_24_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram1_left 0 0 5 7 (-125856929412092) false).map Grid.toRows)
def box30328_24_gram2_left : Option (Grid 12) := box30328_24_gram2_leftRows.map Grid.ofRows
theorem box30328_24_gram2_left_eq : splitChild? row30328Orientation.signs box30328_24_gram1_left 0 0 5 7 (-125856929412092) false = box30328_24_gram2_left := by decide +kernel

def box30328_24_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram1_left 0 0 5 7 (-125856929412092) true).map Grid.toRows)
def box30328_24_gram2_right : Option (Grid 12) := box30328_24_gram2_rightRows.map Grid.ofRows
theorem box30328_24_gram2_right_eq : splitChild? row30328Orientation.signs box30328_24_gram1_left 0 0 5 7 (-125856929412092) true = box30328_24_gram2_right := by decide +kernel

theorem box30328_24_gram3_run : box30328_24_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram2_left

def box30328_24_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram2_left 0 0 0 5 (72042579107136) false).map Grid.toRows)
def box30328_24_gram3_left : Option (Grid 12) := box30328_24_gram3_leftRows.map Grid.ofRows
theorem box30328_24_gram3_left_eq : splitChild? row30328Orientation.signs box30328_24_gram2_left 0 0 0 5 (72042579107136) false = box30328_24_gram3_left := by decide +kernel

def box30328_24_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram2_left 0 0 0 5 (72042579107136) true).map Grid.toRows)
def box30328_24_gram3_right : Option (Grid 12) := box30328_24_gram3_rightRows.map Grid.ofRows
theorem box30328_24_gram3_right_eq : splitChild? row30328Orientation.signs box30328_24_gram2_left 0 0 0 5 (72042579107136) true = box30328_24_gram3_right := by decide +kernel

def box30328_24_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_24_gram5_run0 : Option (Grid 12) := box30328_24_gram5_run0Rows.map Grid.ofRows
theorem box30328_24_gram5_run0_eq : (box30328_24_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram5_run0 := by decide +kernel

theorem box30328_24_gram5_run : box30328_24_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram5_run0 :=
  box30328_24_gram5_run0_eq

def box30328_24_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram5_run0 0 0 0 7 (72042579107136) false).map Grid.toRows)
def box30328_24_gram5_left : Option (Grid 12) := box30328_24_gram5_leftRows.map Grid.ofRows
theorem box30328_24_gram5_left_eq : splitChild? row30328Orientation.signs box30328_24_gram5_run0 0 0 0 7 (72042579107136) false = box30328_24_gram5_left := by decide +kernel

def box30328_24_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram5_run0 0 0 0 7 (72042579107136) true).map Grid.toRows)
def box30328_24_gram5_right : Option (Grid 12) := box30328_24_gram5_rightRows.map Grid.ofRows
theorem box30328_24_gram5_right_eq : splitChild? row30328Orientation.signs box30328_24_gram5_run0 0 0 0 7 (72042579107136) true = box30328_24_gram5_right := by decide +kernel

def box30328_24_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_24_gram13_run0 : Option (Grid 12) := box30328_24_gram13_run0Rows.map Grid.ofRows
theorem box30328_24_gram13_run0_eq : (box30328_24_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_24_gram13_run0 := by decide +kernel

theorem box30328_24_gram13_run : box30328_24_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_24_gram13_run0 :=
  box30328_24_gram13_run0_eq

def box30328_24_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram13_run0 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram13_left : Option (Grid 12) := box30328_24_gram13_leftRows.map Grid.ofRows
theorem box30328_24_gram13_left_eq : splitChild? row30328Orientation.signs box30328_24_gram13_run0 0 0 5 7 (-167131380693633) false = box30328_24_gram13_left := by decide +kernel

def box30328_24_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram13_run0 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram13_right : Option (Grid 12) := box30328_24_gram13_rightRows.map Grid.ofRows
theorem box30328_24_gram13_right_eq : splitChild? row30328Orientation.signs box30328_24_gram13_run0 0 0 5 7 (-167131380693633) true = box30328_24_gram13_right := by decide +kernel

def box30328_24_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_24_gram14_run0 : Option (Grid 12) := box30328_24_gram14_run0Rows.map Grid.ofRows
theorem box30328_24_gram14_run0_eq : (box30328_24_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_24_gram14_run0 := by decide +kernel

theorem box30328_24_gram14_run : box30328_24_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_24_gram14_run0 :=
  box30328_24_gram14_run0_eq

def box30328_24_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram14_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
def box30328_24_gram14_left : Option (Grid 12) := box30328_24_gram14_leftRows.map Grid.ofRows
theorem box30328_24_gram14_left_eq : splitChild? row30328Orientation.signs box30328_24_gram14_run0 0 0 0 5 (94769787918475) false = box30328_24_gram14_left := by decide +kernel

def box30328_24_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram14_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
def box30328_24_gram14_right : Option (Grid 12) := box30328_24_gram14_rightRows.map Grid.ofRows
theorem box30328_24_gram14_right_eq : splitChild? row30328Orientation.signs box30328_24_gram14_run0 0 0 0 5 (94769787918475) true = box30328_24_gram14_right := by decide +kernel

def box30328_24_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram14_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_24_gram30_run0 : Option (Grid 12) := box30328_24_gram30_run0Rows.map Grid.ofRows
theorem box30328_24_gram30_run0_eq : (box30328_24_gram14_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram30_run0 := by decide +kernel

theorem box30328_24_gram30_run : box30328_24_gram14_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram30_run0 :=
  box30328_24_gram30_run0_eq

def box30328_24_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram30_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram30_left : Option (Grid 12) := box30328_24_gram30_leftRows.map Grid.ofRows
theorem box30328_24_gram30_left_eq : splitChild? row30328Orientation.signs box30328_24_gram30_run0 0 0 0 7 (94769787918475) false = box30328_24_gram30_left := by decide +kernel

def box30328_24_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram30_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram30_right : Option (Grid 12) := box30328_24_gram30_rightRows.map Grid.ofRows
theorem box30328_24_gram30_right_eq : splitChild? row30328Orientation.signs box30328_24_gram30_run0 0 0 0 7 (94769787918475) true = box30328_24_gram30_right := by decide +kernel

def box30328_24_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_24_gram85_run0 : Option (Grid 12) := box30328_24_gram85_run0Rows.map Grid.ofRows
theorem box30328_24_gram85_run0_eq : (box30328_24_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_24_gram85_run0 := by decide +kernel

theorem box30328_24_gram85_run : box30328_24_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_24_gram85_run0 :=
  box30328_24_gram85_run0_eq

def box30328_24_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram85_run0 0 0 5 7 (-125856929412092) false).map Grid.toRows)
def box30328_24_gram85_left : Option (Grid 12) := box30328_24_gram85_leftRows.map Grid.ofRows
theorem box30328_24_gram85_left_eq : splitChild? row30328Orientation.signs box30328_24_gram85_run0 0 0 5 7 (-125856929412092) false = box30328_24_gram85_left := by decide +kernel

def box30328_24_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram85_run0 0 0 5 7 (-125856929412092) true).map Grid.toRows)
def box30328_24_gram85_right : Option (Grid 12) := box30328_24_gram85_rightRows.map Grid.ofRows
theorem box30328_24_gram85_right_eq : splitChild? row30328Orientation.signs box30328_24_gram85_run0 0 0 5 7 (-125856929412092) true = box30328_24_gram85_right := by decide +kernel

theorem box30328_24_gram86_run : box30328_24_gram85_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram85_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram85_left

def box30328_24_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram85_left 0 0 0 7 (162951414352494) false).map Grid.toRows)
def box30328_24_gram86_left : Option (Grid 12) := box30328_24_gram86_leftRows.map Grid.ofRows
theorem box30328_24_gram86_left_eq : splitChild? row30328Orientation.signs box30328_24_gram85_left 0 0 0 7 (162951414352494) false = box30328_24_gram86_left := by decide +kernel

def box30328_24_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram85_left 0 0 0 7 (162951414352494) true).map Grid.toRows)
def box30328_24_gram86_right : Option (Grid 12) := box30328_24_gram86_rightRows.map Grid.ofRows
theorem box30328_24_gram86_right_eq : splitChild? row30328Orientation.signs box30328_24_gram85_left 0 0 0 7 (162951414352494) true = box30328_24_gram86_right := by decide +kernel

def box30328_24_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram86_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_24_gram87_run0 : Option (Grid 12) := box30328_24_gram87_run0Rows.map Grid.ofRows
theorem box30328_24_gram87_run0_eq : (box30328_24_gram86_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_24_gram87_run0 := by decide +kernel

theorem box30328_24_gram87_run : box30328_24_gram86_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_24_gram87_run0 :=
  box30328_24_gram87_run0_eq

def box30328_24_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram87_run0 0 0 0 5 (72042579107136) false).map Grid.toRows)
def box30328_24_gram87_left : Option (Grid 12) := box30328_24_gram87_leftRows.map Grid.ofRows
theorem box30328_24_gram87_left_eq : splitChild? row30328Orientation.signs box30328_24_gram87_run0 0 0 0 5 (72042579107136) false = box30328_24_gram87_left := by decide +kernel

def box30328_24_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram87_run0 0 0 0 5 (72042579107136) true).map Grid.toRows)
def box30328_24_gram87_right : Option (Grid 12) := box30328_24_gram87_rightRows.map Grid.ofRows
theorem box30328_24_gram87_right_eq : splitChild? row30328Orientation.signs box30328_24_gram87_run0 0 0 0 5 (72042579107136) true = box30328_24_gram87_right := by decide +kernel

theorem box30328_24_gram89_run : box30328_24_gram87_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram87_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram87_right

def box30328_24_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram87_right 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram89_left : Option (Grid 12) := box30328_24_gram89_leftRows.map Grid.ofRows
theorem box30328_24_gram89_left_eq : splitChild? row30328Orientation.signs box30328_24_gram87_right 0 0 5 7 (-167131380693633) false = box30328_24_gram89_left := by decide +kernel

def box30328_24_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram87_right 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram89_right : Option (Grid 12) := box30328_24_gram89_rightRows.map Grid.ofRows
theorem box30328_24_gram89_right_eq : splitChild? row30328Orientation.signs box30328_24_gram87_right 0 0 5 7 (-167131380693633) true = box30328_24_gram89_right := by decide +kernel

def box30328_24_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_24_gram152_run0 : Option (Grid 12) := box30328_24_gram152_run0Rows.map Grid.ofRows
theorem box30328_24_gram152_run0_eq : (box30328_24_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_24_gram152_run0 := by decide +kernel

theorem box30328_24_gram152_run : box30328_24_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_24_gram152_run0 :=
  box30328_24_gram152_run0_eq

def box30328_24_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram152_run0 0 0 0 7 (117496996729815) false).map Grid.toRows)
def box30328_24_gram152_left : Option (Grid 12) := box30328_24_gram152_leftRows.map Grid.ofRows
theorem box30328_24_gram152_left_eq : splitChild? row30328Orientation.signs box30328_24_gram152_run0 0 0 0 7 (117496996729815) false = box30328_24_gram152_left := by decide +kernel

def box30328_24_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram152_run0 0 0 0 7 (117496996729815) true).map Grid.toRows)
def box30328_24_gram152_right : Option (Grid 12) := box30328_24_gram152_rightRows.map Grid.ofRows
theorem box30328_24_gram152_right_eq : splitChild? row30328Orientation.signs box30328_24_gram152_run0 0 0 0 7 (117496996729815) true = box30328_24_gram152_right := by decide +kernel

theorem box30328_24_gram153_run : box30328_24_gram152_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram152_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram152_left

def box30328_24_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram152_left 0 0 5 7 (-125856929412092) false).map Grid.toRows)
def box30328_24_gram153_left : Option (Grid 12) := box30328_24_gram153_leftRows.map Grid.ofRows
theorem box30328_24_gram153_left_eq : splitChild? row30328Orientation.signs box30328_24_gram152_left 0 0 5 7 (-125856929412092) false = box30328_24_gram153_left := by decide +kernel

def box30328_24_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram152_left 0 0 5 7 (-125856929412092) true).map Grid.toRows)
def box30328_24_gram153_right : Option (Grid 12) := box30328_24_gram153_rightRows.map Grid.ofRows
theorem box30328_24_gram153_right_eq : splitChild? row30328Orientation.signs box30328_24_gram152_left 0 0 5 7 (-125856929412092) true = box30328_24_gram153_right := by decide +kernel

theorem box30328_24_gram154_run : box30328_24_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram153_left

def box30328_24_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram153_left 0 0 0 5 (162951414352494) false).map Grid.toRows)
def box30328_24_gram154_left : Option (Grid 12) := box30328_24_gram154_leftRows.map Grid.ofRows
theorem box30328_24_gram154_left_eq : splitChild? row30328Orientation.signs box30328_24_gram153_left 0 0 0 5 (162951414352494) false = box30328_24_gram154_left := by decide +kernel

def box30328_24_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram153_left 0 0 0 5 (162951414352494) true).map Grid.toRows)
def box30328_24_gram154_right : Option (Grid 12) := box30328_24_gram154_rightRows.map Grid.ofRows
theorem box30328_24_gram154_right_eq : splitChild? row30328Orientation.signs box30328_24_gram153_left 0 0 0 5 (162951414352494) true = box30328_24_gram154_right := by decide +kernel

theorem box30328_24_gram155_run : box30328_24_gram154_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram154_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram154_left

def box30328_24_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram154_left 0 0 0 7 (72042579107136) false).map Grid.toRows)
def box30328_24_gram155_left : Option (Grid 12) := box30328_24_gram155_leftRows.map Grid.ofRows
theorem box30328_24_gram155_left_eq : splitChild? row30328Orientation.signs box30328_24_gram154_left 0 0 0 7 (72042579107136) false = box30328_24_gram155_left := by decide +kernel

def box30328_24_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram154_left 0 0 0 7 (72042579107136) true).map Grid.toRows)
def box30328_24_gram155_right : Option (Grid 12) := box30328_24_gram155_rightRows.map Grid.ofRows
theorem box30328_24_gram155_right_eq : splitChild? row30328Orientation.signs box30328_24_gram154_left 0 0 0 7 (72042579107136) true = box30328_24_gram155_right := by decide +kernel

theorem box30328_24_gram185_run : box30328_24_gram155_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram155_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram155_right

def box30328_24_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram155_right 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram185_left : Option (Grid 12) := box30328_24_gram185_leftRows.map Grid.ofRows
theorem box30328_24_gram185_left_eq : splitChild? row30328Orientation.signs box30328_24_gram155_right 0 0 5 7 (-167131380693633) false = box30328_24_gram185_left := by decide +kernel

def box30328_24_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram155_right 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram185_right : Option (Grid 12) := box30328_24_gram185_rightRows.map Grid.ofRows
theorem box30328_24_gram185_right_eq : splitChild? row30328Orientation.signs box30328_24_gram155_right 0 0 5 7 (-167131380693633) true = box30328_24_gram185_right := by decide +kernel

def box30328_24_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram185_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_24_gram186_run0 : Option (Grid 12) := box30328_24_gram186_run0Rows.map Grid.ofRows
theorem box30328_24_gram186_run0_eq : (box30328_24_gram185_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_24_gram186_run0 := by decide +kernel

theorem box30328_24_gram186_run : box30328_24_gram185_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_24_gram186_run0 :=
  box30328_24_gram186_run0_eq

def box30328_24_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram186_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
def box30328_24_gram186_left : Option (Grid 12) := box30328_24_gram186_leftRows.map Grid.ofRows
theorem box30328_24_gram186_left_eq : splitChild? row30328Orientation.signs box30328_24_gram186_run0 0 0 0 5 (140224205541154) false = box30328_24_gram186_left := by decide +kernel

def box30328_24_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram186_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
def box30328_24_gram186_right : Option (Grid 12) := box30328_24_gram186_rightRows.map Grid.ofRows
theorem box30328_24_gram186_right_eq : splitChild? row30328Orientation.signs box30328_24_gram186_run0 0 0 0 5 (140224205541154) true = box30328_24_gram186_right := by decide +kernel

def box30328_24_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram186_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
def box30328_24_gram187_run0 : Option (Grid 12) := box30328_24_gram187_run0Rows.map Grid.ofRows
theorem box30328_24_gram187_run0_eq : (box30328_24_gram186_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_24_gram187_run0 := by decide +kernel

theorem box30328_24_gram187_run : box30328_24_gram186_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_24_gram187_run0 :=
  box30328_24_gram187_run0_eq

def box30328_24_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram187_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram187_left : Option (Grid 12) := box30328_24_gram187_leftRows.map Grid.ofRows
theorem box30328_24_gram187_left_eq : splitChild? row30328Orientation.signs box30328_24_gram187_run0 0 0 0 7 (94769787918475) false = box30328_24_gram187_left := by decide +kernel

def box30328_24_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram187_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram187_right : Option (Grid 12) := box30328_24_gram187_rightRows.map Grid.ofRows
theorem box30328_24_gram187_right_eq : splitChild? row30328Orientation.signs box30328_24_gram187_run0 0 0 0 7 (94769787918475) true = box30328_24_gram187_right := by decide +kernel

theorem box30328_24_gram188_run : box30328_24_gram187_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram187_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram187_left

def box30328_24_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram187_left 0 0 5 7 (-187768606334403) false).map Grid.toRows)
def box30328_24_gram188_left : Option (Grid 12) := box30328_24_gram188_leftRows.map Grid.ofRows
theorem box30328_24_gram188_left_eq : splitChild? row30328Orientation.signs box30328_24_gram187_left 0 0 5 7 (-187768606334403) false = box30328_24_gram188_left := by decide +kernel

def box30328_24_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram187_left 0 0 5 7 (-187768606334403) true).map Grid.toRows)
def box30328_24_gram188_right : Option (Grid 12) := box30328_24_gram188_rightRows.map Grid.ofRows
theorem box30328_24_gram188_right_eq : splitChild? row30328Orientation.signs box30328_24_gram187_left 0 0 5 7 (-187768606334403) true = box30328_24_gram188_right := by decide +kernel

def box30328_24_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram188_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_24_gram189_run0 : Option (Grid 12) := box30328_24_gram189_run0Rows.map Grid.ofRows
theorem box30328_24_gram189_run0_eq : (box30328_24_gram188_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_24_gram189_run0 := by decide +kernel

theorem box30328_24_gram189_run : box30328_24_gram188_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_24_gram189_run0 :=
  box30328_24_gram189_run0_eq

def box30328_24_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram189_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
def box30328_24_gram189_left : Option (Grid 12) := box30328_24_gram189_leftRows.map Grid.ofRows
theorem box30328_24_gram189_left_eq : splitChild? row30328Orientation.signs box30328_24_gram189_run0 0 0 0 5 (128860601135484) false = box30328_24_gram189_left := by decide +kernel

def box30328_24_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram189_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
def box30328_24_gram189_right : Option (Grid 12) := box30328_24_gram189_rightRows.map Grid.ofRows
theorem box30328_24_gram189_right_eq : splitChild? row30328Orientation.signs box30328_24_gram189_run0 0 0 0 5 (128860601135484) true = box30328_24_gram189_right := by decide +kernel

def box30328_24_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram187_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_24_gram211_run0 : Option (Grid 12) := box30328_24_gram211_run0Rows.map Grid.ofRows
theorem box30328_24_gram211_run0_eq : (box30328_24_gram187_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_24_gram211_run0 := by decide +kernel

theorem box30328_24_gram211_run : box30328_24_gram187_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_24_gram211_run0 :=
  box30328_24_gram211_run0_eq

def box30328_24_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram211_run0 0 0 5 7 (-187768606334403) false).map Grid.toRows)
def box30328_24_gram211_left : Option (Grid 12) := box30328_24_gram211_leftRows.map Grid.ofRows
theorem box30328_24_gram211_left_eq : splitChild? row30328Orientation.signs box30328_24_gram211_run0 0 0 5 7 (-187768606334403) false = box30328_24_gram211_left := by decide +kernel

def box30328_24_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram211_run0 0 0 5 7 (-187768606334403) true).map Grid.toRows)
def box30328_24_gram211_right : Option (Grid 12) := box30328_24_gram211_rightRows.map Grid.ofRows
theorem box30328_24_gram211_right_eq : splitChild? row30328Orientation.signs box30328_24_gram211_run0 0 0 5 7 (-187768606334403) true = box30328_24_gram211_right := by decide +kernel

def box30328_24_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram186_right.bind (run row30328Orientation.signs 2 0x61206052))).map Grid.toRows)
def box30328_24_gram244_run0 : Option (Grid 12) := box30328_24_gram244_run0Rows.map Grid.ofRows
theorem box30328_24_gram244_run0_eq : (box30328_24_gram186_right.bind (run row30328Orientation.signs 2 0x61206052)) = box30328_24_gram244_run0 := by decide +kernel

theorem box30328_24_gram244_run : box30328_24_gram186_right.bind (run row30328Orientation.signs 2 0x61206052) = box30328_24_gram244_run0 :=
  box30328_24_gram244_run0_eq

def box30328_24_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram244_left : Option (Grid 12) := box30328_24_gram244_leftRows.map Grid.ofRows
theorem box30328_24_gram244_left_eq : splitChild? row30328Orientation.signs box30328_24_gram244_run0 0 0 0 7 (94769787918475) false = box30328_24_gram244_left := by decide +kernel

def box30328_24_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram244_right : Option (Grid 12) := box30328_24_gram244_rightRows.map Grid.ofRows
theorem box30328_24_gram244_right_eq : splitChild? row30328Orientation.signs box30328_24_gram244_run0 0 0 0 7 (94769787918475) true = box30328_24_gram244_right := by decide +kernel

def box30328_24_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram185_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75))).map Grid.toRows)
def box30328_24_gram279_run0 : Option (Grid 12) := box30328_24_gram279_run0Rows.map Grid.ofRows
theorem box30328_24_gram279_run0_eq : (box30328_24_gram185_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75)) = box30328_24_gram279_run0 := by decide +kernel

theorem box30328_24_gram279_run : box30328_24_gram185_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75) = box30328_24_gram279_run0 :=
  box30328_24_gram279_run0_eq

def box30328_24_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram279_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
def box30328_24_gram279_left : Option (Grid 12) := box30328_24_gram279_leftRows.map Grid.ofRows
theorem box30328_24_gram279_left_eq : splitChild? row30328Orientation.signs box30328_24_gram279_run0 0 0 0 5 (140224205541154) false = box30328_24_gram279_left := by decide +kernel

def box30328_24_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram279_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
def box30328_24_gram279_right : Option (Grid 12) := box30328_24_gram279_rightRows.map Grid.ofRows
theorem box30328_24_gram279_right_eq : splitChild? row30328Orientation.signs box30328_24_gram279_run0 0 0 0 5 (140224205541154) true = box30328_24_gram279_right := by decide +kernel

def box30328_24_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram279_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_24_gram293_run0 : Option (Grid 12) := box30328_24_gram293_run0Rows.map Grid.ofRows
theorem box30328_24_gram293_run0_eq : (box30328_24_gram279_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram293_run0 := by decide +kernel

theorem box30328_24_gram293_run : box30328_24_gram279_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram293_run0 :=
  box30328_24_gram293_run0_eq

def box30328_24_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram293_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram293_left : Option (Grid 12) := box30328_24_gram293_leftRows.map Grid.ofRows
theorem box30328_24_gram293_left_eq : splitChild? row30328Orientation.signs box30328_24_gram293_run0 0 0 0 7 (94769787918475) false = box30328_24_gram293_left := by decide +kernel

def box30328_24_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram293_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram293_right : Option (Grid 12) := box30328_24_gram293_rightRows.map Grid.ofRows
theorem box30328_24_gram293_right_eq : splitChild? row30328Orientation.signs box30328_24_gram293_run0 0 0 0 7 (94769787918475) true = box30328_24_gram293_right := by decide +kernel

theorem box30328_24_gram320_run : box30328_24_gram154_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram154_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram154_right

def box30328_24_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram154_right 0 0 0 7 (72042579107136) false).map Grid.toRows)
def box30328_24_gram320_left : Option (Grid 12) := box30328_24_gram320_leftRows.map Grid.ofRows
theorem box30328_24_gram320_left_eq : splitChild? row30328Orientation.signs box30328_24_gram154_right 0 0 0 7 (72042579107136) false = box30328_24_gram320_left := by decide +kernel

def box30328_24_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram154_right 0 0 0 7 (72042579107136) true).map Grid.toRows)
def box30328_24_gram320_right : Option (Grid 12) := box30328_24_gram320_rightRows.map Grid.ofRows
theorem box30328_24_gram320_right_eq : splitChild? row30328Orientation.signs box30328_24_gram154_right 0 0 0 7 (72042579107136) true = box30328_24_gram320_right := by decide +kernel

theorem box30328_24_gram321_run : box30328_24_gram320_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram320_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram320_left

def box30328_24_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram320_left 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram321_left : Option (Grid 12) := box30328_24_gram321_leftRows.map Grid.ofRows
theorem box30328_24_gram321_left_eq : splitChild? row30328Orientation.signs box30328_24_gram320_left 0 0 5 7 (-167131380693633) false = box30328_24_gram321_left := by decide +kernel

def box30328_24_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram320_left 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram321_right : Option (Grid 12) := box30328_24_gram321_rightRows.map Grid.ofRows
theorem box30328_24_gram321_right_eq : splitChild? row30328Orientation.signs box30328_24_gram320_left 0 0 5 7 (-167131380693633) true = box30328_24_gram321_right := by decide +kernel

def box30328_24_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram321_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_24_gram322_run0 : Option (Grid 12) := box30328_24_gram322_run0Rows.map Grid.ofRows
theorem box30328_24_gram322_run0_eq : (box30328_24_gram321_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_24_gram322_run0 := by decide +kernel

theorem box30328_24_gram322_run : box30328_24_gram321_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_24_gram322_run0 :=
  box30328_24_gram322_run0_eq

def box30328_24_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram322_run0 0 0 0 5 (185678623163833) false).map Grid.toRows)
def box30328_24_gram322_left : Option (Grid 12) := box30328_24_gram322_leftRows.map Grid.ofRows
theorem box30328_24_gram322_left_eq : splitChild? row30328Orientation.signs box30328_24_gram322_run0 0 0 0 5 (185678623163833) false = box30328_24_gram322_left := by decide +kernel

def box30328_24_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram322_run0 0 0 0 5 (185678623163833) true).map Grid.toRows)
def box30328_24_gram322_right : Option (Grid 12) := box30328_24_gram322_rightRows.map Grid.ofRows
theorem box30328_24_gram322_right_eq : splitChild? row30328Orientation.signs box30328_24_gram322_run0 0 0 0 5 (185678623163833) true = box30328_24_gram322_right := by decide +kernel

def box30328_24_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram322_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150))).map Grid.toRows)
def box30328_24_gram323_run0 : Option (Grid 12) := box30328_24_gram323_run0Rows.map Grid.ofRows
theorem box30328_24_gram323_run0_eq : (box30328_24_gram322_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150)) = box30328_24_gram323_run0 := by decide +kernel

theorem box30328_24_gram323_run : box30328_24_gram322_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150) = box30328_24_gram323_run0 :=
  box30328_24_gram323_run0_eq

def box30328_24_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram323_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
def box30328_24_gram323_left : Option (Grid 12) := box30328_24_gram323_leftRows.map Grid.ofRows
theorem box30328_24_gram323_left_eq : splitChild? row30328Orientation.signs box30328_24_gram323_run0 0 0 0 7 (49315370295797) false = box30328_24_gram323_left := by decide +kernel

def box30328_24_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram323_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
def box30328_24_gram323_right : Option (Grid 12) := box30328_24_gram323_rightRows.map Grid.ofRows
theorem box30328_24_gram323_right_eq : splitChild? row30328Orientation.signs box30328_24_gram323_run0 0 0 0 7 (49315370295797) true = box30328_24_gram323_right := by decide +kernel

theorem box30328_24_gram353_run : box30328_24_gram321_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram321_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram321_right

def box30328_24_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram321_right 0 0 0 5 (185678623163833) false).map Grid.toRows)
def box30328_24_gram353_left : Option (Grid 12) := box30328_24_gram353_leftRows.map Grid.ofRows
theorem box30328_24_gram353_left_eq : splitChild? row30328Orientation.signs box30328_24_gram321_right 0 0 0 5 (185678623163833) false = box30328_24_gram353_left := by decide +kernel

def box30328_24_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram321_right 0 0 0 5 (185678623163833) true).map Grid.toRows)
def box30328_24_gram353_right : Option (Grid 12) := box30328_24_gram353_rightRows.map Grid.ofRows
theorem box30328_24_gram353_right_eq : splitChild? row30328Orientation.signs box30328_24_gram321_right 0 0 0 5 (185678623163833) true = box30328_24_gram353_right := by decide +kernel

def box30328_24_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram353_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_24_gram363_run0 : Option (Grid 12) := box30328_24_gram363_run0Rows.map Grid.ofRows
theorem box30328_24_gram363_run0_eq : (box30328_24_gram353_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_24_gram363_run0 := by decide +kernel

theorem box30328_24_gram363_run : box30328_24_gram353_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_24_gram363_run0 :=
  box30328_24_gram363_run0_eq

def box30328_24_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
def box30328_24_gram363_left : Option (Grid 12) := box30328_24_gram363_leftRows.map Grid.ofRows
theorem box30328_24_gram363_left_eq : splitChild? row30328Orientation.signs box30328_24_gram363_run0 0 0 0 7 (49315370295797) false = box30328_24_gram363_left := by decide +kernel

def box30328_24_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
def box30328_24_gram363_right : Option (Grid 12) := box30328_24_gram363_rightRows.map Grid.ofRows
theorem box30328_24_gram363_right_eq : splitChild? row30328Orientation.signs box30328_24_gram363_run0 0 0 0 7 (49315370295797) true = box30328_24_gram363_right := by decide +kernel

theorem box30328_24_gram371_run : box30328_24_gram363_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram363_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram363_right

def box30328_24_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_right 0 0 5 7 (-146494155052863) false).map Grid.toRows)
def box30328_24_gram371_left : Option (Grid 12) := box30328_24_gram371_leftRows.map Grid.ofRows
theorem box30328_24_gram371_left_eq : splitChild? row30328Orientation.signs box30328_24_gram363_right 0 0 5 7 (-146494155052863) false = box30328_24_gram371_left := by decide +kernel

def box30328_24_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_right 0 0 5 7 (-146494155052863) true).map Grid.toRows)
def box30328_24_gram371_right : Option (Grid 12) := box30328_24_gram371_rightRows.map Grid.ofRows
theorem box30328_24_gram371_right_eq : splitChild? row30328Orientation.signs box30328_24_gram363_right 0 0 5 7 (-146494155052863) true = box30328_24_gram371_right := by decide +kernel

def box30328_24_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram320_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_24_gram390_run0 : Option (Grid 12) := box30328_24_gram390_run0Rows.map Grid.ofRows
theorem box30328_24_gram390_run0_eq : (box30328_24_gram320_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram390_run0 := by decide +kernel

theorem box30328_24_gram390_run : box30328_24_gram320_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram390_run0 :=
  box30328_24_gram390_run0_eq

def box30328_24_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_run0 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram390_left : Option (Grid 12) := box30328_24_gram390_leftRows.map Grid.ofRows
theorem box30328_24_gram390_left_eq : splitChild? row30328Orientation.signs box30328_24_gram390_run0 0 0 5 7 (-167131380693633) false = box30328_24_gram390_left := by decide +kernel

def box30328_24_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_run0 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram390_right : Option (Grid 12) := box30328_24_gram390_rightRows.map Grid.ofRows
theorem box30328_24_gram390_right_eq : splitChild? row30328Orientation.signs box30328_24_gram390_run0 0 0 5 7 (-167131380693633) true = box30328_24_gram390_right := by decide +kernel

theorem box30328_24_gram404_run : box30328_24_gram390_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram390_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram390_right

def box30328_24_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_right 0 0 0 5 (185678623163833) false).map Grid.toRows)
def box30328_24_gram404_left : Option (Grid 12) := box30328_24_gram404_leftRows.map Grid.ofRows
theorem box30328_24_gram404_left_eq : splitChild? row30328Orientation.signs box30328_24_gram390_right 0 0 0 5 (185678623163833) false = box30328_24_gram404_left := by decide +kernel

def box30328_24_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_right 0 0 0 5 (185678623163833) true).map Grid.toRows)
def box30328_24_gram404_right : Option (Grid 12) := box30328_24_gram404_rightRows.map Grid.ofRows
theorem box30328_24_gram404_right_eq : splitChild? row30328Orientation.signs box30328_24_gram390_right 0 0 0 5 (185678623163833) true = box30328_24_gram404_right := by decide +kernel

def box30328_24_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram404_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_24_gram405_run0 : Option (Grid 12) := box30328_24_gram405_run0Rows.map Grid.ofRows
theorem box30328_24_gram405_run0_eq : (box30328_24_gram404_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram405_run0 := by decide +kernel

theorem box30328_24_gram405_run : box30328_24_gram404_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram405_run0 :=
  box30328_24_gram405_run0_eq

def box30328_24_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram405_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram405_left : Option (Grid 12) := box30328_24_gram405_leftRows.map Grid.ofRows
theorem box30328_24_gram405_left_eq : splitChild? row30328Orientation.signs box30328_24_gram405_run0 0 0 0 7 (94769787918475) false = box30328_24_gram405_left := by decide +kernel

def box30328_24_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram405_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram405_right : Option (Grid 12) := box30328_24_gram405_rightRows.map Grid.ofRows
theorem box30328_24_gram405_right_eq : splitChild? row30328Orientation.signs box30328_24_gram405_run0 0 0 0 7 (94769787918475) true = box30328_24_gram405_right := by decide +kernel

def box30328_24_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram405_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_24_gram423_run0 : Option (Grid 12) := box30328_24_gram423_run0Rows.map Grid.ofRows
theorem box30328_24_gram423_run0_eq : (box30328_24_gram405_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram423_run0 := by decide +kernel

theorem box30328_24_gram423_run : box30328_24_gram405_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram423_run0 :=
  box30328_24_gram423_run0_eq

def box30328_24_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram423_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
def box30328_24_gram423_left : Option (Grid 12) := box30328_24_gram423_leftRows.map Grid.ofRows
theorem box30328_24_gram423_left_eq : splitChild? row30328Orientation.signs box30328_24_gram423_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram423_left := by decide +kernel

def box30328_24_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram423_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
def box30328_24_gram423_right : Option (Grid 12) := box30328_24_gram423_rightRows.map Grid.ofRows
theorem box30328_24_gram423_right_eq : splitChild? row30328Orientation.signs box30328_24_gram423_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram423_right := by decide +kernel

theorem box30328_24_gram444_run : box30328_24_gram404_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram404_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram404_right

def box30328_24_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram404_right 0 0 0 7 (94769787918475) false).map Grid.toRows)
def box30328_24_gram444_left : Option (Grid 12) := box30328_24_gram444_leftRows.map Grid.ofRows
theorem box30328_24_gram444_left_eq : splitChild? row30328Orientation.signs box30328_24_gram404_right 0 0 0 7 (94769787918475) false = box30328_24_gram444_left := by decide +kernel

def box30328_24_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram404_right 0 0 0 7 (94769787918475) true).map Grid.toRows)
def box30328_24_gram444_right : Option (Grid 12) := box30328_24_gram444_rightRows.map Grid.ofRows
theorem box30328_24_gram444_right_eq : splitChild? row30328Orientation.signs box30328_24_gram404_right 0 0 0 7 (94769787918475) true = box30328_24_gram444_right := by decide +kernel

theorem box30328_24_gram445_run : box30328_24_gram444_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram444_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram444_left

def box30328_24_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram444_left 0 0 5 7 (-146494155052863) false).map Grid.toRows)
def box30328_24_gram445_left : Option (Grid 12) := box30328_24_gram445_leftRows.map Grid.ofRows
theorem box30328_24_gram445_left_eq : splitChild? row30328Orientation.signs box30328_24_gram444_left 0 0 5 7 (-146494155052863) false = box30328_24_gram445_left := by decide +kernel

def box30328_24_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram444_left 0 0 5 7 (-146494155052863) true).map Grid.toRows)
def box30328_24_gram445_right : Option (Grid 12) := box30328_24_gram445_rightRows.map Grid.ofRows
theorem box30328_24_gram445_right_eq : splitChild? row30328Orientation.signs box30328_24_gram444_left 0 0 5 7 (-146494155052863) true = box30328_24_gram445_right := by decide +kernel

def box30328_24_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram445_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_24_gram453_run0 : Option (Grid 12) := box30328_24_gram453_run0Rows.map Grid.ofRows
theorem box30328_24_gram453_run0_eq : (box30328_24_gram445_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_24_gram453_run0 := by decide +kernel

theorem box30328_24_gram453_run : box30328_24_gram445_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_24_gram453_run0 :=
  box30328_24_gram453_run0_eq

def box30328_24_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram453_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
def box30328_24_gram453_left : Option (Grid 12) := box30328_24_gram453_leftRows.map Grid.ofRows
theorem box30328_24_gram453_left_eq : splitChild? row30328Orientation.signs box30328_24_gram453_run0 0 0 0 5 (197042227569503) false = box30328_24_gram453_left := by decide +kernel

def box30328_24_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram453_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
def box30328_24_gram453_right : Option (Grid 12) := box30328_24_gram453_rightRows.map Grid.ofRows
theorem box30328_24_gram453_right_eq : splitChild? row30328Orientation.signs box30328_24_gram453_run0 0 0 0 5 (197042227569503) true = box30328_24_gram453_right := by decide +kernel

def box30328_24_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram153_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
def box30328_24_gram473_run0 : Option (Grid 12) := box30328_24_gram473_run0Rows.map Grid.ofRows
theorem box30328_24_gram473_run0_eq : (box30328_24_gram153_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_24_gram473_run0 := by decide +kernel

theorem box30328_24_gram473_run : box30328_24_gram153_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_24_gram473_run0 :=
  box30328_24_gram473_run0_eq

def box30328_24_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram473_run0 0 0 0 5 (162951414352494) false).map Grid.toRows)
def box30328_24_gram473_left : Option (Grid 12) := box30328_24_gram473_leftRows.map Grid.ofRows
theorem box30328_24_gram473_left_eq : splitChild? row30328Orientation.signs box30328_24_gram473_run0 0 0 0 5 (162951414352494) false = box30328_24_gram473_left := by decide +kernel

def box30328_24_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram473_run0 0 0 0 5 (162951414352494) true).map Grid.toRows)
def box30328_24_gram473_right : Option (Grid 12) := box30328_24_gram473_rightRows.map Grid.ofRows
theorem box30328_24_gram473_right_eq : splitChild? row30328Orientation.signs box30328_24_gram473_run0 0 0 0 5 (162951414352494) true = box30328_24_gram473_right := by decide +kernel

def box30328_24_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram152_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_24_gram520_run0 : Option (Grid 12) := box30328_24_gram520_run0Rows.map Grid.ofRows
theorem box30328_24_gram520_run0_eq : (box30328_24_gram152_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230)) = box30328_24_gram520_run0 := by decide +kernel

theorem box30328_24_gram520_run : box30328_24_gram152_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230) = box30328_24_gram520_run0 :=
  box30328_24_gram520_run0_eq

def box30328_24_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram520_run0 0 0 5 7 (-125856929412092) false).map Grid.toRows)
def box30328_24_gram520_left : Option (Grid 12) := box30328_24_gram520_leftRows.map Grid.ofRows
theorem box30328_24_gram520_left_eq : splitChild? row30328Orientation.signs box30328_24_gram520_run0 0 0 5 7 (-125856929412092) false = box30328_24_gram520_left := by decide +kernel

def box30328_24_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram520_run0 0 0 5 7 (-125856929412092) true).map Grid.toRows)
def box30328_24_gram520_right : Option (Grid 12) := box30328_24_gram520_rightRows.map Grid.ofRows
theorem box30328_24_gram520_right_eq : splitChild? row30328Orientation.signs box30328_24_gram520_run0 0 0 5 7 (-125856929412092) true = box30328_24_gram520_right := by decide +kernel

theorem box30328_24_gram521_run : box30328_24_gram520_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram520_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram520_left

def box30328_24_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram520_left 0 0 0 5 (162951414352494) false).map Grid.toRows)
def box30328_24_gram521_left : Option (Grid 12) := box30328_24_gram521_leftRows.map Grid.ofRows
theorem box30328_24_gram521_left_eq : splitChild? row30328Orientation.signs box30328_24_gram520_left 0 0 0 5 (162951414352494) false = box30328_24_gram521_left := by decide +kernel

def box30328_24_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram520_left 0 0 0 5 (162951414352494) true).map Grid.toRows)
def box30328_24_gram521_right : Option (Grid 12) := box30328_24_gram521_rightRows.map Grid.ofRows
theorem box30328_24_gram521_right_eq : splitChild? row30328Orientation.signs box30328_24_gram520_left 0 0 0 5 (162951414352494) true = box30328_24_gram521_right := by decide +kernel

theorem box30328_24_gram522_run : box30328_24_gram521_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram521_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram521_left

def box30328_24_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram521_left 0 0 0 7 (162951414352494) false).map Grid.toRows)
def box30328_24_gram522_left : Option (Grid 12) := box30328_24_gram522_leftRows.map Grid.ofRows
theorem box30328_24_gram522_left_eq : splitChild? row30328Orientation.signs box30328_24_gram521_left 0 0 0 7 (162951414352494) false = box30328_24_gram522_left := by decide +kernel

def box30328_24_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram521_left 0 0 0 7 (162951414352494) true).map Grid.toRows)
def box30328_24_gram522_right : Option (Grid 12) := box30328_24_gram522_rightRows.map Grid.ofRows
theorem box30328_24_gram522_right_eq : splitChild? row30328Orientation.signs box30328_24_gram521_left 0 0 0 7 (162951414352494) true = box30328_24_gram522_right := by decide +kernel

def box30328_24_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram522_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_24_gram523_run0 : Option (Grid 12) := box30328_24_gram523_run0Rows.map Grid.ofRows
theorem box30328_24_gram523_run0_eq : (box30328_24_gram522_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_24_gram523_run0 := by decide +kernel

theorem box30328_24_gram523_run : box30328_24_gram522_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_24_gram523_run0 :=
  box30328_24_gram523_run0_eq

def box30328_24_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram523_run0 0 0 5 7 (-167131380693633) false).map Grid.toRows)
def box30328_24_gram523_left : Option (Grid 12) := box30328_24_gram523_leftRows.map Grid.ofRows
theorem box30328_24_gram523_left_eq : splitChild? row30328Orientation.signs box30328_24_gram523_run0 0 0 5 7 (-167131380693633) false = box30328_24_gram523_left := by decide +kernel

def box30328_24_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram523_run0 0 0 5 7 (-167131380693633) true).map Grid.toRows)
def box30328_24_gram523_right : Option (Grid 12) := box30328_24_gram523_rightRows.map Grid.ofRows
theorem box30328_24_gram523_right_eq : splitChild? row30328Orientation.signs box30328_24_gram523_run0 0 0 5 7 (-167131380693633) true = box30328_24_gram523_right := by decide +kernel

def box30328_24_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram523_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_24_gram537_run0 : Option (Grid 12) := box30328_24_gram537_run0Rows.map Grid.ofRows
theorem box30328_24_gram537_run0_eq : (box30328_24_gram523_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_24_gram537_run0 := by decide +kernel

theorem box30328_24_gram537_run : box30328_24_gram523_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_24_gram537_run0 :=
  box30328_24_gram537_run0_eq

def box30328_24_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
def box30328_24_gram537_left : Option (Grid 12) := box30328_24_gram537_leftRows.map Grid.ofRows
theorem box30328_24_gram537_left_eq : splitChild? row30328Orientation.signs box30328_24_gram537_run0 0 0 0 5 (140224205541154) false = box30328_24_gram537_left := by decide +kernel

def box30328_24_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
def box30328_24_gram537_right : Option (Grid 12) := box30328_24_gram537_rightRows.map Grid.ofRows
theorem box30328_24_gram537_right_eq : splitChild? row30328Orientation.signs box30328_24_gram537_run0 0 0 0 5 (140224205541154) true = box30328_24_gram537_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
