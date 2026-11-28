module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_27_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208775267882106, 208959985835573)))).map Grid.toRows)
def box30328_27_start : Option (Grid 12) := box30328_27_startRows.map Grid.ofRows
theorem box30328_27_start_eq : (some (angleStart row30328Pattern row30328Cuts (208775267882106, 208959985835573))) = box30328_27_start := by decide +kernel

def box30328_27_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_27_gram0_run0 : Option (Grid 12) := box30328_27_gram0_run0Rows.map Grid.ofRows
theorem box30328_27_gram0_run0_eq : (box30328_27_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_27_gram0_run0 := by decide +kernel

theorem box30328_27_gram0_run : box30328_27_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_27_gram0_run0 :=
  box30328_27_gram0_run0_eq

def box30328_27_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_run0 0 0 0 5 (118595035286888) false).map Grid.toRows)
def box30328_27_gram0_left : Option (Grid 12) := box30328_27_gram0_leftRows.map Grid.ofRows
theorem box30328_27_gram0_left_eq : splitChild? row30328Orientation.signs box30328_27_gram0_run0 0 0 0 5 (118595035286888) false = box30328_27_gram0_left := by decide +kernel

def box30328_27_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_run0 0 0 0 5 (118595035286888) true).map Grid.toRows)
def box30328_27_gram0_right : Option (Grid 12) := box30328_27_gram0_rightRows.map Grid.ofRows
theorem box30328_27_gram0_right_eq : splitChild? row30328Orientation.signs box30328_27_gram0_run0 0 0 0 5 (118595035286888) true = box30328_27_gram0_right := by decide +kernel

theorem box30328_27_gram1_run : box30328_27_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram0_left

def box30328_27_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_left 0 0 0 7 (118595035286888) false).map Grid.toRows)
def box30328_27_gram1_left : Option (Grid 12) := box30328_27_gram1_leftRows.map Grid.ofRows
theorem box30328_27_gram1_left_eq : splitChild? row30328Orientation.signs box30328_27_gram0_left 0 0 0 7 (118595035286888) false = box30328_27_gram1_left := by decide +kernel

def box30328_27_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_left 0 0 0 7 (118595035286888) true).map Grid.toRows)
def box30328_27_gram1_right : Option (Grid 12) := box30328_27_gram1_rightRows.map Grid.ofRows
theorem box30328_27_gram1_right_eq : splitChild? row30328Orientation.signs box30328_27_gram0_left 0 0 0 7 (118595035286888) true = box30328_27_gram1_right := by decide +kernel

theorem box30328_27_gram2_run : box30328_27_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram1_left

def box30328_27_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram1_left 0 0 5 7 (-127987121999847) false).map Grid.toRows)
def box30328_27_gram2_left : Option (Grid 12) := box30328_27_gram2_leftRows.map Grid.ofRows
theorem box30328_27_gram2_left_eq : splitChild? row30328Orientation.signs box30328_27_gram1_left 0 0 5 7 (-127987121999847) false = box30328_27_gram2_left := by decide +kernel

def box30328_27_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram1_left 0 0 5 7 (-127987121999847) true).map Grid.toRows)
def box30328_27_gram2_right : Option (Grid 12) := box30328_27_gram2_rightRows.map Grid.ofRows
theorem box30328_27_gram2_right_eq : splitChild? row30328Orientation.signs box30328_27_gram1_left 0 0 5 7 (-127987121999847) true = box30328_27_gram2_right := by decide +kernel

def box30328_27_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram2_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_27_gram3_run0 : Option (Grid 12) := box30328_27_gram3_run0Rows.map Grid.ofRows
theorem box30328_27_gram3_run0_eq : (box30328_27_gram2_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_27_gram3_run0 := by decide +kernel

theorem box30328_27_gram3_run : box30328_27_gram2_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_27_gram3_run0 :=
  box30328_27_gram3_run0_eq

def box30328_27_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram3_run0 0 0 0 5 (73412560012546) false).map Grid.toRows)
def box30328_27_gram3_left : Option (Grid 12) := box30328_27_gram3_leftRows.map Grid.ofRows
theorem box30328_27_gram3_left_eq : splitChild? row30328Orientation.signs box30328_27_gram3_run0 0 0 0 5 (73412560012546) false = box30328_27_gram3_left := by decide +kernel

def box30328_27_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram3_run0 0 0 0 5 (73412560012546) true).map Grid.toRows)
def box30328_27_gram3_right : Option (Grid 12) := box30328_27_gram3_rightRows.map Grid.ofRows
theorem box30328_27_gram3_right_eq : splitChild? row30328Orientation.signs box30328_27_gram3_run0 0 0 0 5 (73412560012546) true = box30328_27_gram3_right := by decide +kernel

theorem box30328_27_gram5_run : box30328_27_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram3_right

def box30328_27_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram3_right 0 0 0 7 (73412560012546) false).map Grid.toRows)
def box30328_27_gram5_left : Option (Grid 12) := box30328_27_gram5_leftRows.map Grid.ofRows
theorem box30328_27_gram5_left_eq : splitChild? row30328Orientation.signs box30328_27_gram3_right 0 0 0 7 (73412560012546) false = box30328_27_gram5_left := by decide +kernel

def box30328_27_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram3_right 0 0 0 7 (73412560012546) true).map Grid.toRows)
def box30328_27_gram5_right : Option (Grid 12) := box30328_27_gram5_rightRows.map Grid.ofRows
theorem box30328_27_gram5_right_eq : splitChild? row30328Orientation.signs box30328_27_gram3_right 0 0 0 7 (73412560012546) true = box30328_27_gram5_right := by decide +kernel

def box30328_27_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_27_gram21_run0 : Option (Grid 12) := box30328_27_gram21_run0Rows.map Grid.ofRows
theorem box30328_27_gram21_run0_eq : (box30328_27_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_27_gram21_run0 := by decide +kernel

theorem box30328_27_gram21_run : box30328_27_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_27_gram21_run0 :=
  box30328_27_gram21_run0_eq

def box30328_27_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram21_run0 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram21_left : Option (Grid 12) := box30328_27_gram21_leftRows.map Grid.ofRows
theorem box30328_27_gram21_left_eq : splitChild? row30328Orientation.signs box30328_27_gram21_run0 0 0 5 7 (-168473553917710) false = box30328_27_gram21_left := by decide +kernel

def box30328_27_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram21_run0 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram21_right : Option (Grid 12) := box30328_27_gram21_rightRows.map Grid.ofRows
theorem box30328_27_gram21_right_eq : splitChild? row30328Orientation.signs box30328_27_gram21_run0 0 0 5 7 (-168473553917710) true = box30328_27_gram21_right := by decide +kernel

def box30328_27_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_27_gram22_run0 : Option (Grid 12) := box30328_27_gram22_run0Rows.map Grid.ofRows
theorem box30328_27_gram22_run0_eq : (box30328_27_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_27_gram22_run0 := by decide +kernel

theorem box30328_27_gram22_run : box30328_27_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_27_gram22_run0 :=
  box30328_27_gram22_run0_eq

def box30328_27_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram22_run0 0 0 0 5 (96003797649717) false).map Grid.toRows)
def box30328_27_gram22_left : Option (Grid 12) := box30328_27_gram22_leftRows.map Grid.ofRows
theorem box30328_27_gram22_left_eq : splitChild? row30328Orientation.signs box30328_27_gram22_run0 0 0 0 5 (96003797649717) false = box30328_27_gram22_left := by decide +kernel

def box30328_27_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram22_run0 0 0 0 5 (96003797649717) true).map Grid.toRows)
def box30328_27_gram22_right : Option (Grid 12) := box30328_27_gram22_rightRows.map Grid.ofRows
theorem box30328_27_gram22_right_eq : splitChild? row30328Orientation.signs box30328_27_gram22_run0 0 0 0 5 (96003797649717) true = box30328_27_gram22_right := by decide +kernel

def box30328_27_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram22_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_27_gram52_run0 : Option (Grid 12) := box30328_27_gram52_run0Rows.map Grid.ofRows
theorem box30328_27_gram52_run0_eq : (box30328_27_gram22_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_27_gram52_run0 := by decide +kernel

theorem box30328_27_gram52_run : box30328_27_gram22_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_27_gram52_run0 :=
  box30328_27_gram52_run0_eq

def box30328_27_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram52_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
def box30328_27_gram52_left : Option (Grid 12) := box30328_27_gram52_leftRows.map Grid.ofRows
theorem box30328_27_gram52_left_eq : splitChild? row30328Orientation.signs box30328_27_gram52_run0 0 0 0 7 (96003797649717) false = box30328_27_gram52_left := by decide +kernel

def box30328_27_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram52_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
def box30328_27_gram52_right : Option (Grid 12) := box30328_27_gram52_rightRows.map Grid.ofRows
theorem box30328_27_gram52_right_eq : splitChild? row30328Orientation.signs box30328_27_gram52_run0 0 0 0 7 (96003797649717) true = box30328_27_gram52_right := by decide +kernel

theorem box30328_27_gram53_run : box30328_27_gram52_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram52_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram52_left

def box30328_27_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram52_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
def box30328_27_gram53_left : Option (Grid 12) := box30328_27_gram53_leftRows.map Grid.ofRows
theorem box30328_27_gram53_left_eq : splitChild? row30328Orientation.signs box30328_27_gram52_left 0 0 5 7 (-188716769876642) false = box30328_27_gram53_left := by decide +kernel

def box30328_27_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram52_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
def box30328_27_gram53_right : Option (Grid 12) := box30328_27_gram53_rightRows.map Grid.ofRows
theorem box30328_27_gram53_right_eq : splitChild? row30328Orientation.signs box30328_27_gram52_left 0 0 5 7 (-188716769876642) true = box30328_27_gram53_right := by decide +kernel

def box30328_27_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram52_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_27_gram72_run0 : Option (Grid 12) := box30328_27_gram72_run0Rows.map Grid.ofRows
theorem box30328_27_gram72_run0_eq : (box30328_27_gram52_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_27_gram72_run0 := by decide +kernel

theorem box30328_27_gram72_run : box30328_27_gram52_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_27_gram72_run0 :=
  box30328_27_gram72_run0_eq

def box30328_27_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram72_run0 0 0 5 7 (-188716769876642) false).map Grid.toRows)
def box30328_27_gram72_left : Option (Grid 12) := box30328_27_gram72_leftRows.map Grid.ofRows
theorem box30328_27_gram72_left_eq : splitChild? row30328Orientation.signs box30328_27_gram72_run0 0 0 5 7 (-188716769876642) false = box30328_27_gram72_left := by decide +kernel

def box30328_27_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram72_run0 0 0 5 7 (-188716769876642) true).map Grid.toRows)
def box30328_27_gram72_right : Option (Grid 12) := box30328_27_gram72_rightRows.map Grid.ofRows
theorem box30328_27_gram72_right_eq : splitChild? row30328Orientation.signs box30328_27_gram72_run0 0 0 5 7 (-188716769876642) true = box30328_27_gram72_right := by decide +kernel

def box30328_27_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram72_left.bind (run row30328Orientation.signs 8 0xb3a7a3726372327072b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_27_gram73_run0 : Option (Grid 12) := box30328_27_gram73_run0Rows.map Grid.ofRows
theorem box30328_27_gram73_run0_eq : (box30328_27_gram72_left.bind (run row30328Orientation.signs 8 0xb3a7a3726372327072b5a1b5b2a5ba75)) = box30328_27_gram73_run0 := by decide +kernel

theorem box30328_27_gram73_run : box30328_27_gram72_left.bind (run row30328Orientation.signs 8 0xb3a7a3726372327072b5a1b5b2a5ba75) = box30328_27_gram73_run0 :=
  box30328_27_gram73_run0_eq

def box30328_27_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram73_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
def box30328_27_gram73_left : Option (Grid 12) := box30328_27_gram73_leftRows.map Grid.ofRows
theorem box30328_27_gram73_left_eq : splitChild? row30328Orientation.signs box30328_27_gram73_run0 0 0 0 5 (107299416468302) false = box30328_27_gram73_left := by decide +kernel

def box30328_27_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram73_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
def box30328_27_gram73_right : Option (Grid 12) := box30328_27_gram73_rightRows.map Grid.ofRows
theorem box30328_27_gram73_right_eq : splitChild? row30328Orientation.signs box30328_27_gram73_run0 0 0 0 5 (107299416468302) true = box30328_27_gram73_right := by decide +kernel

def box30328_27_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_27_gram131_run0 : Option (Grid 12) := box30328_27_gram131_run0Rows.map Grid.ofRows
theorem box30328_27_gram131_run0_eq : (box30328_27_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_27_gram131_run0 := by decide +kernel

theorem box30328_27_gram131_run : box30328_27_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_27_gram131_run0 :=
  box30328_27_gram131_run0_eq

def box30328_27_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram131_run0 0 0 5 7 (-127987121999847) false).map Grid.toRows)
def box30328_27_gram131_left : Option (Grid 12) := box30328_27_gram131_leftRows.map Grid.ofRows
theorem box30328_27_gram131_left_eq : splitChild? row30328Orientation.signs box30328_27_gram131_run0 0 0 5 7 (-127987121999847) false = box30328_27_gram131_left := by decide +kernel

def box30328_27_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram131_run0 0 0 5 7 (-127987121999847) true).map Grid.toRows)
def box30328_27_gram131_right : Option (Grid 12) := box30328_27_gram131_rightRows.map Grid.ofRows
theorem box30328_27_gram131_right_eq : splitChild? row30328Orientation.signs box30328_27_gram131_run0 0 0 5 7 (-127987121999847) true = box30328_27_gram131_right := by decide +kernel

theorem box30328_27_gram132_run : box30328_27_gram131_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram131_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram131_left

def box30328_27_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram131_left 0 0 0 7 (163777510561230) false).map Grid.toRows)
def box30328_27_gram132_left : Option (Grid 12) := box30328_27_gram132_leftRows.map Grid.ofRows
theorem box30328_27_gram132_left_eq : splitChild? row30328Orientation.signs box30328_27_gram131_left 0 0 0 7 (163777510561230) false = box30328_27_gram132_left := by decide +kernel

def box30328_27_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram131_left 0 0 0 7 (163777510561230) true).map Grid.toRows)
def box30328_27_gram132_right : Option (Grid 12) := box30328_27_gram132_rightRows.map Grid.ofRows
theorem box30328_27_gram132_right_eq : splitChild? row30328Orientation.signs box30328_27_gram131_left 0 0 0 7 (163777510561230) true = box30328_27_gram132_right := by decide +kernel

def box30328_27_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram132_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_27_gram133_run0 : Option (Grid 12) := box30328_27_gram133_run0Rows.map Grid.ofRows
theorem box30328_27_gram133_run0_eq : (box30328_27_gram132_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_27_gram133_run0 := by decide +kernel

theorem box30328_27_gram133_run : box30328_27_gram132_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_27_gram133_run0 :=
  box30328_27_gram133_run0_eq

def box30328_27_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram133_run0 0 0 0 5 (73412560012546) false).map Grid.toRows)
def box30328_27_gram133_left : Option (Grid 12) := box30328_27_gram133_leftRows.map Grid.ofRows
theorem box30328_27_gram133_left_eq : splitChild? row30328Orientation.signs box30328_27_gram133_run0 0 0 0 5 (73412560012546) false = box30328_27_gram133_left := by decide +kernel

def box30328_27_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram133_run0 0 0 0 5 (73412560012546) true).map Grid.toRows)
def box30328_27_gram133_right : Option (Grid 12) := box30328_27_gram133_rightRows.map Grid.ofRows
theorem box30328_27_gram133_right_eq : splitChild? row30328Orientation.signs box30328_27_gram133_run0 0 0 0 5 (73412560012546) true = box30328_27_gram133_right := by decide +kernel

theorem box30328_27_gram135_run : box30328_27_gram133_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram133_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram133_right

def box30328_27_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram133_right 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram135_left : Option (Grid 12) := box30328_27_gram135_leftRows.map Grid.ofRows
theorem box30328_27_gram135_left_eq : splitChild? row30328Orientation.signs box30328_27_gram133_right 0 0 5 7 (-168473553917710) false = box30328_27_gram135_left := by decide +kernel

def box30328_27_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram133_right 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram135_right : Option (Grid 12) := box30328_27_gram135_rightRows.map Grid.ofRows
theorem box30328_27_gram135_right_eq : splitChild? row30328Orientation.signs box30328_27_gram133_right 0 0 5 7 (-168473553917710) true = box30328_27_gram135_right := by decide +kernel

theorem box30328_27_gram200_run : box30328_27_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram0_right

def box30328_27_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_right 0 0 0 7 (118595035286888) false).map Grid.toRows)
def box30328_27_gram200_left : Option (Grid 12) := box30328_27_gram200_leftRows.map Grid.ofRows
theorem box30328_27_gram200_left_eq : splitChild? row30328Orientation.signs box30328_27_gram0_right 0 0 0 7 (118595035286888) false = box30328_27_gram200_left := by decide +kernel

def box30328_27_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram0_right 0 0 0 7 (118595035286888) true).map Grid.toRows)
def box30328_27_gram200_right : Option (Grid 12) := box30328_27_gram200_rightRows.map Grid.ofRows
theorem box30328_27_gram200_right_eq : splitChild? row30328Orientation.signs box30328_27_gram0_right 0 0 0 7 (118595035286888) true = box30328_27_gram200_right := by decide +kernel

theorem box30328_27_gram201_run : box30328_27_gram200_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram200_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram200_left

def box30328_27_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram200_left 0 0 5 7 (-127987121999847) false).map Grid.toRows)
def box30328_27_gram201_left : Option (Grid 12) := box30328_27_gram201_leftRows.map Grid.ofRows
theorem box30328_27_gram201_left_eq : splitChild? row30328Orientation.signs box30328_27_gram200_left 0 0 5 7 (-127987121999847) false = box30328_27_gram201_left := by decide +kernel

def box30328_27_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram200_left 0 0 5 7 (-127987121999847) true).map Grid.toRows)
def box30328_27_gram201_right : Option (Grid 12) := box30328_27_gram201_rightRows.map Grid.ofRows
theorem box30328_27_gram201_right_eq : splitChild? row30328Orientation.signs box30328_27_gram200_left 0 0 5 7 (-127987121999847) true = box30328_27_gram201_right := by decide +kernel

theorem box30328_27_gram202_run : box30328_27_gram201_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram201_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram201_left

def box30328_27_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram201_left 0 0 0 5 (163777510561230) false).map Grid.toRows)
def box30328_27_gram202_left : Option (Grid 12) := box30328_27_gram202_leftRows.map Grid.ofRows
theorem box30328_27_gram202_left_eq : splitChild? row30328Orientation.signs box30328_27_gram201_left 0 0 0 5 (163777510561230) false = box30328_27_gram202_left := by decide +kernel

def box30328_27_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram201_left 0 0 0 5 (163777510561230) true).map Grid.toRows)
def box30328_27_gram202_right : Option (Grid 12) := box30328_27_gram202_rightRows.map Grid.ofRows
theorem box30328_27_gram202_right_eq : splitChild? row30328Orientation.signs box30328_27_gram201_left 0 0 0 5 (163777510561230) true = box30328_27_gram202_right := by decide +kernel

theorem box30328_27_gram203_run : box30328_27_gram202_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram202_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram202_left

def box30328_27_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram202_left 0 0 0 7 (73412560012546) false).map Grid.toRows)
def box30328_27_gram203_left : Option (Grid 12) := box30328_27_gram203_leftRows.map Grid.ofRows
theorem box30328_27_gram203_left_eq : splitChild? row30328Orientation.signs box30328_27_gram202_left 0 0 0 7 (73412560012546) false = box30328_27_gram203_left := by decide +kernel

def box30328_27_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram202_left 0 0 0 7 (73412560012546) true).map Grid.toRows)
def box30328_27_gram203_right : Option (Grid 12) := box30328_27_gram203_rightRows.map Grid.ofRows
theorem box30328_27_gram203_right_eq : splitChild? row30328Orientation.signs box30328_27_gram202_left 0 0 0 7 (73412560012546) true = box30328_27_gram203_right := by decide +kernel

theorem box30328_27_gram204_run : box30328_27_gram203_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram203_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram203_left

def box30328_27_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram203_left 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram204_left : Option (Grid 12) := box30328_27_gram204_leftRows.map Grid.ofRows
theorem box30328_27_gram204_left_eq : splitChild? row30328Orientation.signs box30328_27_gram203_left 0 0 5 7 (-168473553917710) false = box30328_27_gram204_left := by decide +kernel

def box30328_27_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram203_left 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram204_right : Option (Grid 12) := box30328_27_gram204_rightRows.map Grid.ofRows
theorem box30328_27_gram204_right_eq : splitChild? row30328Orientation.signs box30328_27_gram203_left 0 0 5 7 (-168473553917710) true = box30328_27_gram204_right := by decide +kernel

def box30328_27_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram204_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_27_gram205_run0 : Option (Grid 12) := box30328_27_gram205_run0Rows.map Grid.ofRows
theorem box30328_27_gram205_run0_eq : (box30328_27_gram204_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram205_run0 := by decide +kernel

theorem box30328_27_gram205_run : box30328_27_gram204_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram205_run0 :=
  box30328_27_gram205_run0_eq

def box30328_27_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram205_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
def box30328_27_gram205_left : Option (Grid 12) := box30328_27_gram205_leftRows.map Grid.ofRows
theorem box30328_27_gram205_left_eq : splitChild? row30328Orientation.signs box30328_27_gram205_run0 0 0 0 5 (141186272924059) false = box30328_27_gram205_left := by decide +kernel

def box30328_27_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram205_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
def box30328_27_gram205_right : Option (Grid 12) := box30328_27_gram205_rightRows.map Grid.ofRows
theorem box30328_27_gram205_right_eq : splitChild? row30328Orientation.signs box30328_27_gram205_run0 0 0 0 5 (141186272924059) true = box30328_27_gram205_right := by decide +kernel

theorem box30328_27_gram239_run : box30328_27_gram203_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram203_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram203_right

def box30328_27_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram203_right 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram239_left : Option (Grid 12) := box30328_27_gram239_leftRows.map Grid.ofRows
theorem box30328_27_gram239_left_eq : splitChild? row30328Orientation.signs box30328_27_gram203_right 0 0 5 7 (-168473553917710) false = box30328_27_gram239_left := by decide +kernel

def box30328_27_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram203_right 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram239_right : Option (Grid 12) := box30328_27_gram239_rightRows.map Grid.ofRows
theorem box30328_27_gram239_right_eq : splitChild? row30328Orientation.signs box30328_27_gram203_right 0 0 5 7 (-168473553917710) true = box30328_27_gram239_right := by decide +kernel

theorem box30328_27_gram240_run : box30328_27_gram239_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram239_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram239_left

def box30328_27_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram239_left 0 0 0 5 (141186272924059) false).map Grid.toRows)
def box30328_27_gram240_left : Option (Grid 12) := box30328_27_gram240_leftRows.map Grid.ofRows
theorem box30328_27_gram240_left_eq : splitChild? row30328Orientation.signs box30328_27_gram239_left 0 0 0 5 (141186272924059) false = box30328_27_gram240_left := by decide +kernel

def box30328_27_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram239_left 0 0 0 5 (141186272924059) true).map Grid.toRows)
def box30328_27_gram240_right : Option (Grid 12) := box30328_27_gram240_rightRows.map Grid.ofRows
theorem box30328_27_gram240_right_eq : splitChild? row30328Orientation.signs box30328_27_gram239_left 0 0 0 5 (141186272924059) true = box30328_27_gram240_right := by decide +kernel

theorem box30328_27_gram241_run : box30328_27_gram240_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram240_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram240_left

def box30328_27_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram240_left 0 0 0 7 (96003797649717) false).map Grid.toRows)
def box30328_27_gram241_left : Option (Grid 12) := box30328_27_gram241_leftRows.map Grid.ofRows
theorem box30328_27_gram241_left_eq : splitChild? row30328Orientation.signs box30328_27_gram240_left 0 0 0 7 (96003797649717) false = box30328_27_gram241_left := by decide +kernel

def box30328_27_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram240_left 0 0 0 7 (96003797649717) true).map Grid.toRows)
def box30328_27_gram241_right : Option (Grid 12) := box30328_27_gram241_rightRows.map Grid.ofRows
theorem box30328_27_gram241_right_eq : splitChild? row30328Orientation.signs box30328_27_gram240_left 0 0 0 7 (96003797649717) true = box30328_27_gram241_right := by decide +kernel

theorem box30328_27_gram242_run : box30328_27_gram241_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram241_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram241_left

def box30328_27_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram241_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
def box30328_27_gram242_left : Option (Grid 12) := box30328_27_gram242_leftRows.map Grid.ofRows
theorem box30328_27_gram242_left_eq : splitChild? row30328Orientation.signs box30328_27_gram241_left 0 0 5 7 (-188716769876642) false = box30328_27_gram242_left := by decide +kernel

def box30328_27_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram241_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
def box30328_27_gram242_right : Option (Grid 12) := box30328_27_gram242_rightRows.map Grid.ofRows
theorem box30328_27_gram242_right_eq : splitChild? row30328Orientation.signs box30328_27_gram241_left 0 0 5 7 (-188716769876642) true = box30328_27_gram242_right := by decide +kernel

def box30328_27_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram242_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_27_gram243_run0 : Option (Grid 12) := box30328_27_gram243_run0Rows.map Grid.ofRows
theorem box30328_27_gram243_run0_eq : (box30328_27_gram242_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram243_run0 := by decide +kernel

theorem box30328_27_gram243_run : box30328_27_gram242_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram243_run0 :=
  box30328_27_gram243_run0_eq

def box30328_27_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram243_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
def box30328_27_gram243_left : Option (Grid 12) := box30328_27_gram243_leftRows.map Grid.ofRows
theorem box30328_27_gram243_left_eq : splitChild? row30328Orientation.signs box30328_27_gram243_run0 0 0 0 5 (129890654105473) false = box30328_27_gram243_left := by decide +kernel

def box30328_27_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram243_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
def box30328_27_gram243_right : Option (Grid 12) := box30328_27_gram243_rightRows.map Grid.ofRows
theorem box30328_27_gram243_right_eq : splitChild? row30328Orientation.signs box30328_27_gram243_run0 0 0 0 5 (129890654105473) true = box30328_27_gram243_right := by decide +kernel

def box30328_27_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram241_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_27_gram273_run0 : Option (Grid 12) := box30328_27_gram273_run0Rows.map Grid.ofRows
theorem box30328_27_gram273_run0_eq : (box30328_27_gram241_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_27_gram273_run0 := by decide +kernel

theorem box30328_27_gram273_run : box30328_27_gram241_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_27_gram273_run0 :=
  box30328_27_gram273_run0_eq

def box30328_27_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram273_run0 0 0 5 7 (-188716769876642) false).map Grid.toRows)
def box30328_27_gram273_left : Option (Grid 12) := box30328_27_gram273_leftRows.map Grid.ofRows
theorem box30328_27_gram273_left_eq : splitChild? row30328Orientation.signs box30328_27_gram273_run0 0 0 5 7 (-188716769876642) false = box30328_27_gram273_left := by decide +kernel

def box30328_27_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram273_run0 0 0 5 7 (-188716769876642) true).map Grid.toRows)
def box30328_27_gram273_right : Option (Grid 12) := box30328_27_gram273_rightRows.map Grid.ofRows
theorem box30328_27_gram273_right_eq : splitChild? row30328Orientation.signs box30328_27_gram273_run0 0 0 5 7 (-188716769876642) true = box30328_27_gram273_right := by decide +kernel

def box30328_27_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram239_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_27_gram339_run0 : Option (Grid 12) := box30328_27_gram339_run0Rows.map Grid.ofRows
theorem box30328_27_gram339_run0_eq : (box30328_27_gram239_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_27_gram339_run0 := by decide +kernel

theorem box30328_27_gram339_run : box30328_27_gram239_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_27_gram339_run0 :=
  box30328_27_gram339_run0_eq

def box30328_27_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram339_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
def box30328_27_gram339_left : Option (Grid 12) := box30328_27_gram339_leftRows.map Grid.ofRows
theorem box30328_27_gram339_left_eq : splitChild? row30328Orientation.signs box30328_27_gram339_run0 0 0 0 5 (141186272924059) false = box30328_27_gram339_left := by decide +kernel

def box30328_27_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram339_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
def box30328_27_gram339_right : Option (Grid 12) := box30328_27_gram339_rightRows.map Grid.ofRows
theorem box30328_27_gram339_right_eq : splitChild? row30328Orientation.signs box30328_27_gram339_run0 0 0 0 5 (141186272924059) true = box30328_27_gram339_right := by decide +kernel

def box30328_27_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram339_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_27_gram357_run0 : Option (Grid 12) := box30328_27_gram357_run0Rows.map Grid.ofRows
theorem box30328_27_gram357_run0_eq : (box30328_27_gram339_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram357_run0 := by decide +kernel

theorem box30328_27_gram357_run : box30328_27_gram339_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram357_run0 :=
  box30328_27_gram357_run0_eq

def box30328_27_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram357_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
def box30328_27_gram357_left : Option (Grid 12) := box30328_27_gram357_leftRows.map Grid.ofRows
theorem box30328_27_gram357_left_eq : splitChild? row30328Orientation.signs box30328_27_gram357_run0 0 0 0 7 (96003797649717) false = box30328_27_gram357_left := by decide +kernel

def box30328_27_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram357_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
def box30328_27_gram357_right : Option (Grid 12) := box30328_27_gram357_rightRows.map Grid.ofRows
theorem box30328_27_gram357_right_eq : splitChild? row30328Orientation.signs box30328_27_gram357_run0 0 0 0 7 (96003797649717) true = box30328_27_gram357_right := by decide +kernel

def box30328_27_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram357_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_27_gram365_run0 : Option (Grid 12) := box30328_27_gram365_run0Rows.map Grid.ofRows
theorem box30328_27_gram365_run0_eq : (box30328_27_gram357_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram365_run0 := by decide +kernel

theorem box30328_27_gram365_run : box30328_27_gram357_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram365_run0 :=
  box30328_27_gram365_run0_eq

def box30328_27_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram365_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
def box30328_27_gram365_left : Option (Grid 12) := box30328_27_gram365_leftRows.map Grid.ofRows
theorem box30328_27_gram365_left_eq : splitChild? row30328Orientation.signs box30328_27_gram365_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram365_left := by decide +kernel

def box30328_27_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram365_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
def box30328_27_gram365_right : Option (Grid 12) := box30328_27_gram365_rightRows.map Grid.ofRows
theorem box30328_27_gram365_right_eq : splitChild? row30328Orientation.signs box30328_27_gram365_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram365_right := by decide +kernel

theorem box30328_27_gram392_run : box30328_27_gram202_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram202_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram202_right

def box30328_27_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram202_right 0 0 0 7 (73412560012546) false).map Grid.toRows)
def box30328_27_gram392_left : Option (Grid 12) := box30328_27_gram392_leftRows.map Grid.ofRows
theorem box30328_27_gram392_left_eq : splitChild? row30328Orientation.signs box30328_27_gram202_right 0 0 0 7 (73412560012546) false = box30328_27_gram392_left := by decide +kernel

def box30328_27_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram202_right 0 0 0 7 (73412560012546) true).map Grid.toRows)
def box30328_27_gram392_right : Option (Grid 12) := box30328_27_gram392_rightRows.map Grid.ofRows
theorem box30328_27_gram392_right_eq : splitChild? row30328Orientation.signs box30328_27_gram202_right 0 0 0 7 (73412560012546) true = box30328_27_gram392_right := by decide +kernel

theorem box30328_27_gram393_run : box30328_27_gram392_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram392_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram392_left

def box30328_27_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram392_left 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram393_left : Option (Grid 12) := box30328_27_gram393_leftRows.map Grid.ofRows
theorem box30328_27_gram393_left_eq : splitChild? row30328Orientation.signs box30328_27_gram392_left 0 0 5 7 (-168473553917710) false = box30328_27_gram393_left := by decide +kernel

def box30328_27_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram392_left 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram393_right : Option (Grid 12) := box30328_27_gram393_rightRows.map Grid.ofRows
theorem box30328_27_gram393_right_eq : splitChild? row30328Orientation.signs box30328_27_gram392_left 0 0 5 7 (-168473553917710) true = box30328_27_gram393_right := by decide +kernel

def box30328_27_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram393_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_27_gram394_run0 : Option (Grid 12) := box30328_27_gram394_run0Rows.map Grid.ofRows
theorem box30328_27_gram394_run0_eq : (box30328_27_gram393_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_27_gram394_run0 := by decide +kernel

theorem box30328_27_gram394_run : box30328_27_gram393_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_27_gram394_run0 :=
  box30328_27_gram394_run0_eq

def box30328_27_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram394_run0 0 0 0 5 (186368748198401) false).map Grid.toRows)
def box30328_27_gram394_left : Option (Grid 12) := box30328_27_gram394_leftRows.map Grid.ofRows
theorem box30328_27_gram394_left_eq : splitChild? row30328Orientation.signs box30328_27_gram394_run0 0 0 0 5 (186368748198401) false = box30328_27_gram394_left := by decide +kernel

def box30328_27_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram394_run0 0 0 0 5 (186368748198401) true).map Grid.toRows)
def box30328_27_gram394_right : Option (Grid 12) := box30328_27_gram394_rightRows.map Grid.ofRows
theorem box30328_27_gram394_right_eq : splitChild? row30328Orientation.signs box30328_27_gram394_run0 0 0 0 5 (186368748198401) true = box30328_27_gram394_right := by decide +kernel

def box30328_27_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram394_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_27_gram395_run0 : Option (Grid 12) := box30328_27_gram395_run0Rows.map Grid.ofRows
theorem box30328_27_gram395_run0_eq : (box30328_27_gram394_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_27_gram395_run0 := by decide +kernel

theorem box30328_27_gram395_run : box30328_27_gram394_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_27_gram395_run0 :=
  box30328_27_gram395_run0_eq

def box30328_27_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram395_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
def box30328_27_gram395_left : Option (Grid 12) := box30328_27_gram395_leftRows.map Grid.ofRows
theorem box30328_27_gram395_left_eq : splitChild? row30328Orientation.signs box30328_27_gram395_run0 0 0 0 7 (50821322375375) false = box30328_27_gram395_left := by decide +kernel

def box30328_27_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram395_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
def box30328_27_gram395_right : Option (Grid 12) := box30328_27_gram395_rightRows.map Grid.ofRows
theorem box30328_27_gram395_right_eq : splitChild? row30328Orientation.signs box30328_27_gram395_run0 0 0 0 7 (50821322375375) true = box30328_27_gram395_right := by decide +kernel

theorem box30328_27_gram401_run : box30328_27_gram395_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram395_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram395_right

def box30328_27_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram395_right 0 0 5 7 (-188716769876642) false).map Grid.toRows)
def box30328_27_gram401_left : Option (Grid 12) := box30328_27_gram401_leftRows.map Grid.ofRows
theorem box30328_27_gram401_left_eq : splitChild? row30328Orientation.signs box30328_27_gram395_right 0 0 5 7 (-188716769876642) false = box30328_27_gram401_left := by decide +kernel

def box30328_27_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram395_right 0 0 5 7 (-188716769876642) true).map Grid.toRows)
def box30328_27_gram401_right : Option (Grid 12) := box30328_27_gram401_rightRows.map Grid.ofRows
theorem box30328_27_gram401_right_eq : splitChild? row30328Orientation.signs box30328_27_gram395_right 0 0 5 7 (-188716769876642) true = box30328_27_gram401_right := by decide +kernel

def box30328_27_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram394_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_27_gram416_run0 : Option (Grid 12) := box30328_27_gram416_run0Rows.map Grid.ofRows
theorem box30328_27_gram416_run0_eq : (box30328_27_gram394_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram416_run0 := by decide +kernel

theorem box30328_27_gram416_run : box30328_27_gram394_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram416_run0 :=
  box30328_27_gram416_run0_eq

def box30328_27_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram416_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
def box30328_27_gram416_left : Option (Grid 12) := box30328_27_gram416_leftRows.map Grid.ofRows
theorem box30328_27_gram416_left_eq : splitChild? row30328Orientation.signs box30328_27_gram416_run0 0 0 0 7 (50821322375375) false = box30328_27_gram416_left := by decide +kernel

def box30328_27_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram416_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
def box30328_27_gram416_right : Option (Grid 12) := box30328_27_gram416_rightRows.map Grid.ofRows
theorem box30328_27_gram416_right_eq : splitChild? row30328Orientation.signs box30328_27_gram416_run0 0 0 0 7 (50821322375375) true = box30328_27_gram416_right := by decide +kernel

theorem box30328_27_gram437_run : box30328_27_gram393_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram393_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram393_right

def box30328_27_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram393_right 0 0 0 5 (186368748198401) false).map Grid.toRows)
def box30328_27_gram437_left : Option (Grid 12) := box30328_27_gram437_leftRows.map Grid.ofRows
theorem box30328_27_gram437_left_eq : splitChild? row30328Orientation.signs box30328_27_gram393_right 0 0 0 5 (186368748198401) false = box30328_27_gram437_left := by decide +kernel

def box30328_27_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram393_right 0 0 0 5 (186368748198401) true).map Grid.toRows)
def box30328_27_gram437_right : Option (Grid 12) := box30328_27_gram437_rightRows.map Grid.ofRows
theorem box30328_27_gram437_right_eq : splitChild? row30328Orientation.signs box30328_27_gram393_right 0 0 0 5 (186368748198401) true = box30328_27_gram437_right := by decide +kernel

def box30328_27_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram437_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_27_gram447_run0 : Option (Grid 12) := box30328_27_gram447_run0Rows.map Grid.ofRows
theorem box30328_27_gram447_run0_eq : (box30328_27_gram437_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_27_gram447_run0 := by decide +kernel

theorem box30328_27_gram447_run : box30328_27_gram437_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_27_gram447_run0 :=
  box30328_27_gram447_run0_eq

def box30328_27_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram447_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
def box30328_27_gram447_left : Option (Grid 12) := box30328_27_gram447_leftRows.map Grid.ofRows
theorem box30328_27_gram447_left_eq : splitChild? row30328Orientation.signs box30328_27_gram447_run0 0 0 0 7 (50821322375375) false = box30328_27_gram447_left := by decide +kernel

def box30328_27_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram447_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
def box30328_27_gram447_right : Option (Grid 12) := box30328_27_gram447_rightRows.map Grid.ofRows
theorem box30328_27_gram447_right_eq : splitChild? row30328Orientation.signs box30328_27_gram447_run0 0 0 0 7 (50821322375375) true = box30328_27_gram447_right := by decide +kernel

theorem box30328_27_gram455_run : box30328_27_gram447_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram447_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram447_right

def box30328_27_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram447_right 0 0 5 7 (-148230337958779) false).map Grid.toRows)
def box30328_27_gram455_left : Option (Grid 12) := box30328_27_gram455_leftRows.map Grid.ofRows
theorem box30328_27_gram455_left_eq : splitChild? row30328Orientation.signs box30328_27_gram447_right 0 0 5 7 (-148230337958779) false = box30328_27_gram455_left := by decide +kernel

def box30328_27_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram447_right 0 0 5 7 (-148230337958779) true).map Grid.toRows)
def box30328_27_gram455_right : Option (Grid 12) := box30328_27_gram455_rightRows.map Grid.ofRows
theorem box30328_27_gram455_right_eq : splitChild? row30328Orientation.signs box30328_27_gram447_right 0 0 5 7 (-148230337958779) true = box30328_27_gram455_right := by decide +kernel

def box30328_27_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram455_left.bind (run row30328Orientation.signs 2 0x6120ba75))).map Grid.toRows)
def box30328_27_gram456_run0 : Option (Grid 12) := box30328_27_gram456_run0Rows.map Grid.ofRows
theorem box30328_27_gram456_run0_eq : (box30328_27_gram455_left.bind (run row30328Orientation.signs 2 0x6120ba75)) = box30328_27_gram456_run0 := by decide +kernel

theorem box30328_27_gram456_run : box30328_27_gram455_left.bind (run row30328Orientation.signs 2 0x6120ba75) = box30328_27_gram456_run0 :=
  box30328_27_gram456_run0_eq

def box30328_27_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram456_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
def box30328_27_gram456_left : Option (Grid 12) := box30328_27_gram456_leftRows.map Grid.ofRows
theorem box30328_27_gram456_left_eq : splitChild? row30328Orientation.signs box30328_27_gram456_run0 0 0 0 5 (197664367016987) false = box30328_27_gram456_left := by decide +kernel

def box30328_27_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram456_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
def box30328_27_gram456_right : Option (Grid 12) := box30328_27_gram456_rightRows.map Grid.ofRows
theorem box30328_27_gram456_right_eq : splitChild? row30328Orientation.signs box30328_27_gram456_run0 0 0 0 5 (197664367016987) true = box30328_27_gram456_right := by decide +kernel

def box30328_27_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram455_right.bind (run row30328Orientation.signs 2 0xa6b7ba75))).map Grid.toRows)
def box30328_27_gram469_run0 : Option (Grid 12) := box30328_27_gram469_run0Rows.map Grid.ofRows
theorem box30328_27_gram469_run0_eq : (box30328_27_gram455_right.bind (run row30328Orientation.signs 2 0xa6b7ba75)) = box30328_27_gram469_run0 := by decide +kernel

theorem box30328_27_gram469_run : box30328_27_gram455_right.bind (run row30328Orientation.signs 2 0xa6b7ba75) = box30328_27_gram469_run0 :=
  box30328_27_gram469_run0_eq

def box30328_27_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram469_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
def box30328_27_gram469_left : Option (Grid 12) := box30328_27_gram469_leftRows.map Grid.ofRows
theorem box30328_27_gram469_left_eq : splitChild? row30328Orientation.signs box30328_27_gram469_run0 0 0 0 5 (197664367016987) false = box30328_27_gram469_left := by decide +kernel

def box30328_27_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram469_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
def box30328_27_gram469_right : Option (Grid 12) := box30328_27_gram469_rightRows.map Grid.ofRows
theorem box30328_27_gram469_right_eq : splitChild? row30328Orientation.signs box30328_27_gram469_run0 0 0 0 5 (197664367016987) true = box30328_27_gram469_right := by decide +kernel

def box30328_27_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram392_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_27_gram482_run0 : Option (Grid 12) := box30328_27_gram482_run0Rows.map Grid.ofRows
theorem box30328_27_gram482_run0_eq : (box30328_27_gram392_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram482_run0 := by decide +kernel

theorem box30328_27_gram482_run : box30328_27_gram392_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram482_run0 :=
  box30328_27_gram482_run0_eq

def box30328_27_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_run0 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram482_left : Option (Grid 12) := box30328_27_gram482_leftRows.map Grid.ofRows
theorem box30328_27_gram482_left_eq : splitChild? row30328Orientation.signs box30328_27_gram482_run0 0 0 5 7 (-168473553917710) false = box30328_27_gram482_left := by decide +kernel

def box30328_27_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_run0 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram482_right : Option (Grid 12) := box30328_27_gram482_rightRows.map Grid.ofRows
theorem box30328_27_gram482_right_eq : splitChild? row30328Orientation.signs box30328_27_gram482_run0 0 0 5 7 (-168473553917710) true = box30328_27_gram482_right := by decide +kernel

theorem box30328_27_gram496_run : box30328_27_gram482_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram482_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram482_right

def box30328_27_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_right 0 0 0 5 (186368748198401) false).map Grid.toRows)
def box30328_27_gram496_left : Option (Grid 12) := box30328_27_gram496_leftRows.map Grid.ofRows
theorem box30328_27_gram496_left_eq : splitChild? row30328Orientation.signs box30328_27_gram482_right 0 0 0 5 (186368748198401) false = box30328_27_gram496_left := by decide +kernel

def box30328_27_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_right 0 0 0 5 (186368748198401) true).map Grid.toRows)
def box30328_27_gram496_right : Option (Grid 12) := box30328_27_gram496_rightRows.map Grid.ofRows
theorem box30328_27_gram496_right_eq : splitChild? row30328Orientation.signs box30328_27_gram482_right 0 0 0 5 (186368748198401) true = box30328_27_gram496_right := by decide +kernel

theorem box30328_27_gram497_run : box30328_27_gram496_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram496_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram496_left

def box30328_27_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram496_left 0 0 0 7 (96003797649717) false).map Grid.toRows)
def box30328_27_gram497_left : Option (Grid 12) := box30328_27_gram497_leftRows.map Grid.ofRows
theorem box30328_27_gram497_left_eq : splitChild? row30328Orientation.signs box30328_27_gram496_left 0 0 0 7 (96003797649717) false = box30328_27_gram497_left := by decide +kernel

def box30328_27_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram496_left 0 0 0 7 (96003797649717) true).map Grid.toRows)
def box30328_27_gram497_right : Option (Grid 12) := box30328_27_gram497_rightRows.map Grid.ofRows
theorem box30328_27_gram497_right_eq : splitChild? row30328Orientation.signs box30328_27_gram496_left 0 0 0 7 (96003797649717) true = box30328_27_gram497_right := by decide +kernel

theorem box30328_27_gram498_run : box30328_27_gram497_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram497_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram497_left

def box30328_27_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram497_left 0 0 5 7 (-148230337958779) false).map Grid.toRows)
def box30328_27_gram498_left : Option (Grid 12) := box30328_27_gram498_leftRows.map Grid.ofRows
theorem box30328_27_gram498_left_eq : splitChild? row30328Orientation.signs box30328_27_gram497_left 0 0 5 7 (-148230337958779) false = box30328_27_gram498_left := by decide +kernel

def box30328_27_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram497_left 0 0 5 7 (-148230337958779) true).map Grid.toRows)
def box30328_27_gram498_right : Option (Grid 12) := box30328_27_gram498_rightRows.map Grid.ofRows
theorem box30328_27_gram498_right_eq : splitChild? row30328Orientation.signs box30328_27_gram497_left 0 0 5 7 (-148230337958779) true = box30328_27_gram498_right := by decide +kernel

theorem box30328_27_gram540_run : box30328_27_gram496_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram496_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram496_right

def box30328_27_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram496_right 0 0 0 7 (96003797649717) false).map Grid.toRows)
def box30328_27_gram540_left : Option (Grid 12) := box30328_27_gram540_leftRows.map Grid.ofRows
theorem box30328_27_gram540_left_eq : splitChild? row30328Orientation.signs box30328_27_gram496_right 0 0 0 7 (96003797649717) false = box30328_27_gram540_left := by decide +kernel

def box30328_27_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram496_right 0 0 0 7 (96003797649717) true).map Grid.toRows)
def box30328_27_gram540_right : Option (Grid 12) := box30328_27_gram540_rightRows.map Grid.ofRows
theorem box30328_27_gram540_right_eq : splitChild? row30328Orientation.signs box30328_27_gram496_right 0 0 0 7 (96003797649717) true = box30328_27_gram540_right := by decide +kernel

theorem box30328_27_gram541_run : box30328_27_gram540_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram540_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram540_left

def box30328_27_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram540_left 0 0 5 7 (-148230337958779) false).map Grid.toRows)
def box30328_27_gram541_left : Option (Grid 12) := box30328_27_gram541_leftRows.map Grid.ofRows
theorem box30328_27_gram541_left_eq : splitChild? row30328Orientation.signs box30328_27_gram540_left 0 0 5 7 (-148230337958779) false = box30328_27_gram541_left := by decide +kernel

def box30328_27_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram540_left 0 0 5 7 (-148230337958779) true).map Grid.toRows)
def box30328_27_gram541_right : Option (Grid 12) := box30328_27_gram541_rightRows.map Grid.ofRows
theorem box30328_27_gram541_right_eq : splitChild? row30328Orientation.signs box30328_27_gram540_left 0 0 5 7 (-148230337958779) true = box30328_27_gram541_right := by decide +kernel

def box30328_27_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram201_right.bind (run row30328Orientation.signs 3 0x75a665b765a7))).map Grid.toRows)
def box30328_27_gram573_run0 : Option (Grid 12) := box30328_27_gram573_run0Rows.map Grid.ofRows
theorem box30328_27_gram573_run0_eq : (box30328_27_gram201_right.bind (run row30328Orientation.signs 3 0x75a665b765a7)) = box30328_27_gram573_run0 := by decide +kernel

theorem box30328_27_gram573_run : box30328_27_gram201_right.bind (run row30328Orientation.signs 3 0x75a665b765a7) = box30328_27_gram573_run0 :=
  box30328_27_gram573_run0_eq

def box30328_27_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram573_run0 0 0 0 5 (163777510561230) false).map Grid.toRows)
def box30328_27_gram573_left : Option (Grid 12) := box30328_27_gram573_leftRows.map Grid.ofRows
theorem box30328_27_gram573_left_eq : splitChild? row30328Orientation.signs box30328_27_gram573_run0 0 0 0 5 (163777510561230) false = box30328_27_gram573_left := by decide +kernel

def box30328_27_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram573_run0 0 0 0 5 (163777510561230) true).map Grid.toRows)
def box30328_27_gram573_right : Option (Grid 12) := box30328_27_gram573_rightRows.map Grid.ofRows
theorem box30328_27_gram573_right_eq : splitChild? row30328Orientation.signs box30328_27_gram573_run0 0 0 0 5 (163777510561230) true = box30328_27_gram573_right := by decide +kernel

def box30328_27_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram573_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
def box30328_27_gram585_run0 : Option (Grid 12) := box30328_27_gram585_run0Rows.map Grid.ofRows
theorem box30328_27_gram585_run0_eq : (box30328_27_gram573_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_27_gram585_run0 := by decide +kernel

theorem box30328_27_gram585_run : box30328_27_gram573_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_27_gram585_run0 :=
  box30328_27_gram585_run0_eq

def box30328_27_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram585_run0 0 0 0 7 (73412560012546) false).map Grid.toRows)
def box30328_27_gram585_left : Option (Grid 12) := box30328_27_gram585_leftRows.map Grid.ofRows
theorem box30328_27_gram585_left_eq : splitChild? row30328Orientation.signs box30328_27_gram585_run0 0 0 0 7 (73412560012546) false = box30328_27_gram585_left := by decide +kernel

def box30328_27_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram585_run0 0 0 0 7 (73412560012546) true).map Grid.toRows)
def box30328_27_gram585_right : Option (Grid 12) := box30328_27_gram585_rightRows.map Grid.ofRows
theorem box30328_27_gram585_right_eq : splitChild? row30328Orientation.signs box30328_27_gram585_run0 0 0 0 7 (73412560012546) true = box30328_27_gram585_right := by decide +kernel

def box30328_27_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram200_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_27_gram626_run0 : Option (Grid 12) := box30328_27_gram626_run0Rows.map Grid.ofRows
theorem box30328_27_gram626_run0_eq : (box30328_27_gram200_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_27_gram626_run0 := by decide +kernel

theorem box30328_27_gram626_run : box30328_27_gram200_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_27_gram626_run0 :=
  box30328_27_gram626_run0_eq

def box30328_27_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram626_run0 0 0 5 7 (-127987121999847) false).map Grid.toRows)
def box30328_27_gram626_left : Option (Grid 12) := box30328_27_gram626_leftRows.map Grid.ofRows
theorem box30328_27_gram626_left_eq : splitChild? row30328Orientation.signs box30328_27_gram626_run0 0 0 5 7 (-127987121999847) false = box30328_27_gram626_left := by decide +kernel

def box30328_27_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram626_run0 0 0 5 7 (-127987121999847) true).map Grid.toRows)
def box30328_27_gram626_right : Option (Grid 12) := box30328_27_gram626_rightRows.map Grid.ofRows
theorem box30328_27_gram626_right_eq : splitChild? row30328Orientation.signs box30328_27_gram626_run0 0 0 5 7 (-127987121999847) true = box30328_27_gram626_right := by decide +kernel

theorem box30328_27_gram627_run : box30328_27_gram626_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram626_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram626_left

def box30328_27_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram626_left 0 0 0 5 (163777510561230) false).map Grid.toRows)
def box30328_27_gram627_left : Option (Grid 12) := box30328_27_gram627_leftRows.map Grid.ofRows
theorem box30328_27_gram627_left_eq : splitChild? row30328Orientation.signs box30328_27_gram626_left 0 0 0 5 (163777510561230) false = box30328_27_gram627_left := by decide +kernel

def box30328_27_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram626_left 0 0 0 5 (163777510561230) true).map Grid.toRows)
def box30328_27_gram627_right : Option (Grid 12) := box30328_27_gram627_rightRows.map Grid.ofRows
theorem box30328_27_gram627_right_eq : splitChild? row30328Orientation.signs box30328_27_gram626_left 0 0 0 5 (163777510561230) true = box30328_27_gram627_right := by decide +kernel

theorem box30328_27_gram628_run : box30328_27_gram627_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram627_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram627_left

def box30328_27_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram627_left 0 0 0 7 (163777510561230) false).map Grid.toRows)
def box30328_27_gram628_left : Option (Grid 12) := box30328_27_gram628_leftRows.map Grid.ofRows
theorem box30328_27_gram628_left_eq : splitChild? row30328Orientation.signs box30328_27_gram627_left 0 0 0 7 (163777510561230) false = box30328_27_gram628_left := by decide +kernel

def box30328_27_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram627_left 0 0 0 7 (163777510561230) true).map Grid.toRows)
def box30328_27_gram628_right : Option (Grid 12) := box30328_27_gram628_rightRows.map Grid.ofRows
theorem box30328_27_gram628_right_eq : splitChild? row30328Orientation.signs box30328_27_gram627_left 0 0 0 7 (163777510561230) true = box30328_27_gram628_right := by decide +kernel

theorem box30328_27_gram629_run : box30328_27_gram628_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram628_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram628_left

def box30328_27_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram628_left 0 0 5 7 (-168473553917710) false).map Grid.toRows)
def box30328_27_gram629_left : Option (Grid 12) := box30328_27_gram629_leftRows.map Grid.ofRows
theorem box30328_27_gram629_left_eq : splitChild? row30328Orientation.signs box30328_27_gram628_left 0 0 5 7 (-168473553917710) false = box30328_27_gram629_left := by decide +kernel

def box30328_27_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram628_left 0 0 5 7 (-168473553917710) true).map Grid.toRows)
def box30328_27_gram629_right : Option (Grid 12) := box30328_27_gram629_rightRows.map Grid.ofRows
theorem box30328_27_gram629_right_eq : splitChild? row30328Orientation.signs box30328_27_gram628_left 0 0 5 7 (-168473553917710) true = box30328_27_gram629_right := by decide +kernel

def box30328_27_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram629_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_27_gram641_run0 : Option (Grid 12) := box30328_27_gram641_run0Rows.map Grid.ofRows
theorem box30328_27_gram641_run0_eq : (box30328_27_gram629_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_27_gram641_run0 := by decide +kernel

theorem box30328_27_gram641_run : box30328_27_gram629_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_27_gram641_run0 :=
  box30328_27_gram641_run0_eq

def box30328_27_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram641_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
def box30328_27_gram641_left : Option (Grid 12) := box30328_27_gram641_leftRows.map Grid.ofRows
theorem box30328_27_gram641_left_eq : splitChild? row30328Orientation.signs box30328_27_gram641_run0 0 0 0 5 (141186272924059) false = box30328_27_gram641_left := by decide +kernel

def box30328_27_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram641_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
def box30328_27_gram641_right : Option (Grid 12) := box30328_27_gram641_rightRows.map Grid.ofRows
theorem box30328_27_gram641_right_eq : splitChild? row30328Orientation.signs box30328_27_gram641_run0 0 0 0 5 (141186272924059) true = box30328_27_gram641_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
