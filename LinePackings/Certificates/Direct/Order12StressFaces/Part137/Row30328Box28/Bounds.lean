module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_28_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208959985835573, 209144703789039)))).map Grid.toRows)
def box30328_28_start : Option (Grid 12) := box30328_28_startRows.map Grid.ofRows
theorem box30328_28_start_eq : (some (angleStart row30328Pattern row30328Cuts (208959985835573, 209144703789039))) = box30328_28_start := by decide +kernel

def box30328_28_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_28_gram0_run0 : Option (Grid 12) := box30328_28_gram0_run0Rows.map Grid.ofRows
theorem box30328_28_gram0_run0_eq : (box30328_28_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_28_gram0_run0 := by decide +kernel

theorem box30328_28_gram0_run : box30328_28_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_28_gram0_run0 :=
  box30328_28_gram0_run0_eq

def box30328_28_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram0_run0 0 0 0 5 (118961533023874) false).map Grid.toRows)
def box30328_28_gram0_left : Option (Grid 12) := box30328_28_gram0_leftRows.map Grid.ofRows
theorem box30328_28_gram0_left_eq : splitChild? row30328Orientation.signs box30328_28_gram0_run0 0 0 0 5 (118961533023874) false = box30328_28_gram0_left := by decide +kernel

def box30328_28_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram0_run0 0 0 0 5 (118961533023874) true).map Grid.toRows)
def box30328_28_gram0_right : Option (Grid 12) := box30328_28_gram0_rightRows.map Grid.ofRows
theorem box30328_28_gram0_right_eq : splitChild? row30328Orientation.signs box30328_28_gram0_run0 0 0 0 5 (118961533023874) true = box30328_28_gram0_right := by decide +kernel

theorem box30328_28_gram1_run : box30328_28_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram0_left

def box30328_28_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram0_left 0 0 0 7 (118961533023874) false).map Grid.toRows)
def box30328_28_gram1_left : Option (Grid 12) := box30328_28_gram1_leftRows.map Grid.ofRows
theorem box30328_28_gram1_left_eq : splitChild? row30328Orientation.signs box30328_28_gram0_left 0 0 0 7 (118961533023874) false = box30328_28_gram1_left := by decide +kernel

def box30328_28_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram0_left 0 0 0 7 (118961533023874) true).map Grid.toRows)
def box30328_28_gram1_right : Option (Grid 12) := box30328_28_gram1_rightRows.map Grid.ofRows
theorem box30328_28_gram1_right_eq : splitChild? row30328Orientation.signs box30328_28_gram0_left 0 0 0 7 (118961533023874) true = box30328_28_gram1_right := by decide +kernel

theorem box30328_28_gram2_run : box30328_28_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram1_left

def box30328_28_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram1_left 0 0 5 7 (-128712684135011) false).map Grid.toRows)
def box30328_28_gram2_left : Option (Grid 12) := box30328_28_gram2_leftRows.map Grid.ofRows
theorem box30328_28_gram2_left_eq : splitChild? row30328Orientation.signs box30328_28_gram1_left 0 0 5 7 (-128712684135011) false = box30328_28_gram2_left := by decide +kernel

def box30328_28_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram1_left 0 0 5 7 (-128712684135011) true).map Grid.toRows)
def box30328_28_gram2_right : Option (Grid 12) := box30328_28_gram2_rightRows.map Grid.ofRows
theorem box30328_28_gram2_right_eq : splitChild? row30328Orientation.signs box30328_28_gram1_left 0 0 5 7 (-128712684135011) true = box30328_28_gram2_right := by decide +kernel

def box30328_28_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram2_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_28_gram3_run0 : Option (Grid 12) := box30328_28_gram3_run0Rows.map Grid.ofRows
theorem box30328_28_gram3_run0_eq : (box30328_28_gram2_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_28_gram3_run0 := by decide +kernel

theorem box30328_28_gram3_run : box30328_28_gram2_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_28_gram3_run0 :=
  box30328_28_gram3_run0_eq

def box30328_28_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram3_run0 0 0 0 5 (73869947641292) false).map Grid.toRows)
def box30328_28_gram3_left : Option (Grid 12) := box30328_28_gram3_leftRows.map Grid.ofRows
theorem box30328_28_gram3_left_eq : splitChild? row30328Orientation.signs box30328_28_gram3_run0 0 0 0 5 (73869947641292) false = box30328_28_gram3_left := by decide +kernel

def box30328_28_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram3_run0 0 0 0 5 (73869947641292) true).map Grid.toRows)
def box30328_28_gram3_right : Option (Grid 12) := box30328_28_gram3_rightRows.map Grid.ofRows
theorem box30328_28_gram3_right_eq : splitChild? row30328Orientation.signs box30328_28_gram3_run0 0 0 0 5 (73869947641292) true = box30328_28_gram3_right := by decide +kernel

theorem box30328_28_gram5_run : box30328_28_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram3_right

def box30328_28_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram3_right 0 0 0 7 (73869947641292) false).map Grid.toRows)
def box30328_28_gram5_left : Option (Grid 12) := box30328_28_gram5_leftRows.map Grid.ofRows
theorem box30328_28_gram5_left_eq : splitChild? row30328Orientation.signs box30328_28_gram3_right 0 0 0 7 (73869947641292) false = box30328_28_gram5_left := by decide +kernel

def box30328_28_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram3_right 0 0 0 7 (73869947641292) true).map Grid.toRows)
def box30328_28_gram5_right : Option (Grid 12) := box30328_28_gram5_rightRows.map Grid.ofRows
theorem box30328_28_gram5_right_eq : splitChild? row30328Orientation.signs box30328_28_gram3_right 0 0 0 7 (73869947641292) true = box30328_28_gram5_right := by decide +kernel

def box30328_28_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230))).map Grid.toRows)
def box30328_28_gram21_run0 : Option (Grid 12) := box30328_28_gram21_run0Rows.map Grid.ofRows
theorem box30328_28_gram21_run0_eq : (box30328_28_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230)) = box30328_28_gram21_run0 := by decide +kernel

theorem box30328_28_gram21_run : box30328_28_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230) = box30328_28_gram21_run0 :=
  box30328_28_gram21_run0_eq

def box30328_28_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram21_run0 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram21_left : Option (Grid 12) := box30328_28_gram21_leftRows.map Grid.ofRows
theorem box30328_28_gram21_left_eq : splitChild? row30328Orientation.signs box30328_28_gram21_run0 0 0 5 7 (-168928693962025) false = box30328_28_gram21_left := by decide +kernel

def box30328_28_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram21_run0 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram21_right : Option (Grid 12) := box30328_28_gram21_rightRows.map Grid.ofRows
theorem box30328_28_gram21_right_eq : splitChild? row30328Orientation.signs box30328_28_gram21_run0 0 0 5 7 (-168928693962025) true = box30328_28_gram21_right := by decide +kernel

def box30328_28_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_28_gram22_run0 : Option (Grid 12) := box30328_28_gram22_run0Rows.map Grid.ofRows
theorem box30328_28_gram22_run0_eq : (box30328_28_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_28_gram22_run0 := by decide +kernel

theorem box30328_28_gram22_run : box30328_28_gram21_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_28_gram22_run0 :=
  box30328_28_gram22_run0_eq

def box30328_28_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram22_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
def box30328_28_gram22_left : Option (Grid 12) := box30328_28_gram22_leftRows.map Grid.ofRows
theorem box30328_28_gram22_left_eq : splitChild? row30328Orientation.signs box30328_28_gram22_run0 0 0 0 5 (96415740332583) false = box30328_28_gram22_left := by decide +kernel

def box30328_28_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram22_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
def box30328_28_gram22_right : Option (Grid 12) := box30328_28_gram22_rightRows.map Grid.ofRows
theorem box30328_28_gram22_right_eq : splitChild? row30328Orientation.signs box30328_28_gram22_run0 0 0 0 5 (96415740332583) true = box30328_28_gram22_right := by decide +kernel

def box30328_28_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram22_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_28_gram23_run0 : Option (Grid 12) := box30328_28_gram23_run0Rows.map Grid.ofRows
theorem box30328_28_gram23_run0_eq : (box30328_28_gram22_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram23_run0 := by decide +kernel

theorem box30328_28_gram23_run : box30328_28_gram22_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram23_run0 :=
  box30328_28_gram23_run0_eq

def box30328_28_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram23_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram23_left : Option (Grid 12) := box30328_28_gram23_leftRows.map Grid.ofRows
theorem box30328_28_gram23_left_eq : splitChild? row30328Orientation.signs box30328_28_gram23_run0 0 0 0 7 (96415740332583) false = box30328_28_gram23_left := by decide +kernel

def box30328_28_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram23_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram23_right : Option (Grid 12) := box30328_28_gram23_rightRows.map Grid.ofRows
theorem box30328_28_gram23_right_eq : splitChild? row30328Orientation.signs box30328_28_gram23_run0 0 0 0 7 (96415740332583) true = box30328_28_gram23_right := by decide +kernel

def box30328_28_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram22_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_28_gram52_run0 : Option (Grid 12) := box30328_28_gram52_run0Rows.map Grid.ofRows
theorem box30328_28_gram52_run0_eq : (box30328_28_gram22_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_28_gram52_run0 := by decide +kernel

theorem box30328_28_gram52_run : box30328_28_gram22_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_28_gram52_run0 :=
  box30328_28_gram52_run0_eq

def box30328_28_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram52_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram52_left : Option (Grid 12) := box30328_28_gram52_leftRows.map Grid.ofRows
theorem box30328_28_gram52_left_eq : splitChild? row30328Orientation.signs box30328_28_gram52_run0 0 0 0 7 (96415740332583) false = box30328_28_gram52_left := by decide +kernel

def box30328_28_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram52_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram52_right : Option (Grid 12) := box30328_28_gram52_rightRows.map Grid.ofRows
theorem box30328_28_gram52_right_eq : splitChild? row30328Orientation.signs box30328_28_gram52_run0 0 0 0 7 (96415740332583) true = box30328_28_gram52_right := by decide +kernel

theorem box30328_28_gram53_run : box30328_28_gram52_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram52_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram52_left

def box30328_28_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram52_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
def box30328_28_gram53_left : Option (Grid 12) := box30328_28_gram53_leftRows.map Grid.ofRows
theorem box30328_28_gram53_left_eq : splitChild? row30328Orientation.signs box30328_28_gram52_left 0 0 5 7 (-189036698875532) false = box30328_28_gram53_left := by decide +kernel

def box30328_28_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram52_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
def box30328_28_gram53_right : Option (Grid 12) := box30328_28_gram53_rightRows.map Grid.ofRows
theorem box30328_28_gram53_right_eq : splitChild? row30328Orientation.signs box30328_28_gram52_left 0 0 5 7 (-189036698875532) true = box30328_28_gram53_right := by decide +kernel

def box30328_28_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram53_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_28_gram54_run0 : Option (Grid 12) := box30328_28_gram54_run0Rows.map Grid.ofRows
theorem box30328_28_gram54_run0_eq : (box30328_28_gram53_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram54_run0 := by decide +kernel

theorem box30328_28_gram54_run : box30328_28_gram53_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram54_run0 :=
  box30328_28_gram54_run0_eq

def box30328_28_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram54_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
def box30328_28_gram54_left : Option (Grid 12) := box30328_28_gram54_leftRows.map Grid.ofRows
theorem box30328_28_gram54_left_eq : splitChild? row30328Orientation.signs box30328_28_gram54_run0 0 0 0 5 (107688636678228) false = box30328_28_gram54_left := by decide +kernel

def box30328_28_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram54_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
def box30328_28_gram54_right : Option (Grid 12) := box30328_28_gram54_rightRows.map Grid.ofRows
theorem box30328_28_gram54_right_eq : splitChild? row30328Orientation.signs box30328_28_gram54_run0 0 0 0 5 (107688636678228) true = box30328_28_gram54_right := by decide +kernel

def box30328_28_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram52_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_28_gram78_run0 : Option (Grid 12) := box30328_28_gram78_run0Rows.map Grid.ofRows
theorem box30328_28_gram78_run0_eq : (box30328_28_gram52_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_28_gram78_run0 := by decide +kernel

theorem box30328_28_gram78_run : box30328_28_gram52_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_28_gram78_run0 :=
  box30328_28_gram78_run0_eq

def box30328_28_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram78_run0 0 0 5 7 (-189036698875532) false).map Grid.toRows)
def box30328_28_gram78_left : Option (Grid 12) := box30328_28_gram78_leftRows.map Grid.ofRows
theorem box30328_28_gram78_left_eq : splitChild? row30328Orientation.signs box30328_28_gram78_run0 0 0 5 7 (-189036698875532) false = box30328_28_gram78_left := by decide +kernel

def box30328_28_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram78_run0 0 0 5 7 (-189036698875532) true).map Grid.toRows)
def box30328_28_gram78_right : Option (Grid 12) := box30328_28_gram78_rightRows.map Grid.ofRows
theorem box30328_28_gram78_right_eq : splitChild? row30328Orientation.signs box30328_28_gram78_run0 0 0 5 7 (-189036698875532) true = box30328_28_gram78_right := by decide +kernel

def box30328_28_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram78_left.bind (run row30328Orientation.signs 8 0xb0a56372a051327072b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_28_gram79_run0 : Option (Grid 12) := box30328_28_gram79_run0Rows.map Grid.ofRows
theorem box30328_28_gram79_run0_eq : (box30328_28_gram78_left.bind (run row30328Orientation.signs 8 0xb0a56372a051327072b5a1b5b2a5ba75)) = box30328_28_gram79_run0 := by decide +kernel

theorem box30328_28_gram79_run : box30328_28_gram78_left.bind (run row30328Orientation.signs 8 0xb0a56372a051327072b5a1b5b2a5ba75) = box30328_28_gram79_run0 :=
  box30328_28_gram79_run0_eq

def box30328_28_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram79_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
def box30328_28_gram79_left : Option (Grid 12) := box30328_28_gram79_leftRows.map Grid.ofRows
theorem box30328_28_gram79_left_eq : splitChild? row30328Orientation.signs box30328_28_gram79_run0 0 0 0 5 (107688636678228) false = box30328_28_gram79_left := by decide +kernel

def box30328_28_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram79_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
def box30328_28_gram79_right : Option (Grid 12) := box30328_28_gram79_rightRows.map Grid.ofRows
theorem box30328_28_gram79_right_eq : splitChild? row30328Orientation.signs box30328_28_gram79_run0 0 0 0 5 (107688636678228) true = box30328_28_gram79_right := by decide +kernel

def box30328_28_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a672607272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_28_gram141_run0 : Option (Grid 12) := box30328_28_gram141_run0Rows.map Grid.ofRows
theorem box30328_28_gram141_run0_eq : (box30328_28_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a672607272a6a67272a6a67272a6a0737230)) = box30328_28_gram141_run0 := by decide +kernel

theorem box30328_28_gram141_run : box30328_28_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a672607272a6a67272a6a67272a6a0737230) = box30328_28_gram141_run0 :=
  box30328_28_gram141_run0_eq

def box30328_28_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram141_run0 0 0 5 7 (-128712684135011) false).map Grid.toRows)
def box30328_28_gram141_left : Option (Grid 12) := box30328_28_gram141_leftRows.map Grid.ofRows
theorem box30328_28_gram141_left_eq : splitChild? row30328Orientation.signs box30328_28_gram141_run0 0 0 5 7 (-128712684135011) false = box30328_28_gram141_left := by decide +kernel

def box30328_28_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram141_run0 0 0 5 7 (-128712684135011) true).map Grid.toRows)
def box30328_28_gram141_right : Option (Grid 12) := box30328_28_gram141_rightRows.map Grid.ofRows
theorem box30328_28_gram141_right_eq : splitChild? row30328Orientation.signs box30328_28_gram141_run0 0 0 5 7 (-128712684135011) true = box30328_28_gram141_right := by decide +kernel

theorem box30328_28_gram142_run : box30328_28_gram141_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram141_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram141_left

def box30328_28_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram141_left 0 0 0 7 (164053118406456) false).map Grid.toRows)
def box30328_28_gram142_left : Option (Grid 12) := box30328_28_gram142_leftRows.map Grid.ofRows
theorem box30328_28_gram142_left_eq : splitChild? row30328Orientation.signs box30328_28_gram141_left 0 0 0 7 (164053118406456) false = box30328_28_gram142_left := by decide +kernel

def box30328_28_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram141_left 0 0 0 7 (164053118406456) true).map Grid.toRows)
def box30328_28_gram142_right : Option (Grid 12) := box30328_28_gram142_rightRows.map Grid.ofRows
theorem box30328_28_gram142_right_eq : splitChild? row30328Orientation.signs box30328_28_gram141_left 0 0 0 7 (164053118406456) true = box30328_28_gram142_right := by decide +kernel

def box30328_28_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram142_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_28_gram143_run0 : Option (Grid 12) := box30328_28_gram143_run0Rows.map Grid.ofRows
theorem box30328_28_gram143_run0_eq : (box30328_28_gram142_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_28_gram143_run0 := by decide +kernel

theorem box30328_28_gram143_run : box30328_28_gram142_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_28_gram143_run0 :=
  box30328_28_gram143_run0_eq

def box30328_28_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram143_run0 0 0 0 5 (73869947641292) false).map Grid.toRows)
def box30328_28_gram143_left : Option (Grid 12) := box30328_28_gram143_leftRows.map Grid.ofRows
theorem box30328_28_gram143_left_eq : splitChild? row30328Orientation.signs box30328_28_gram143_run0 0 0 0 5 (73869947641292) false = box30328_28_gram143_left := by decide +kernel

def box30328_28_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram143_run0 0 0 0 5 (73869947641292) true).map Grid.toRows)
def box30328_28_gram143_right : Option (Grid 12) := box30328_28_gram143_rightRows.map Grid.ofRows
theorem box30328_28_gram143_right_eq : splitChild? row30328Orientation.signs box30328_28_gram143_run0 0 0 0 5 (73869947641292) true = box30328_28_gram143_right := by decide +kernel

theorem box30328_28_gram145_run : box30328_28_gram143_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram143_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram143_right

def box30328_28_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram143_right 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram145_left : Option (Grid 12) := box30328_28_gram145_leftRows.map Grid.ofRows
theorem box30328_28_gram145_left_eq : splitChild? row30328Orientation.signs box30328_28_gram143_right 0 0 5 7 (-168928693962025) false = box30328_28_gram145_left := by decide +kernel

def box30328_28_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram143_right 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram145_right : Option (Grid 12) := box30328_28_gram145_rightRows.map Grid.ofRows
theorem box30328_28_gram145_right_eq : splitChild? row30328Orientation.signs box30328_28_gram143_right 0 0 5 7 (-168928693962025) true = box30328_28_gram145_right := by decide +kernel

def box30328_28_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_28_gram210_run0 : Option (Grid 12) := box30328_28_gram210_run0Rows.map Grid.ofRows
theorem box30328_28_gram210_run0_eq : (box30328_28_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_28_gram210_run0 := by decide +kernel

theorem box30328_28_gram210_run : box30328_28_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_28_gram210_run0 :=
  box30328_28_gram210_run0_eq

def box30328_28_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram210_run0 0 0 0 7 (118961533023874) false).map Grid.toRows)
def box30328_28_gram210_left : Option (Grid 12) := box30328_28_gram210_leftRows.map Grid.ofRows
theorem box30328_28_gram210_left_eq : splitChild? row30328Orientation.signs box30328_28_gram210_run0 0 0 0 7 (118961533023874) false = box30328_28_gram210_left := by decide +kernel

def box30328_28_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram210_run0 0 0 0 7 (118961533023874) true).map Grid.toRows)
def box30328_28_gram210_right : Option (Grid 12) := box30328_28_gram210_rightRows.map Grid.ofRows
theorem box30328_28_gram210_right_eq : splitChild? row30328Orientation.signs box30328_28_gram210_run0 0 0 0 7 (118961533023874) true = box30328_28_gram210_right := by decide +kernel

theorem box30328_28_gram211_run : box30328_28_gram210_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram210_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram210_left

def box30328_28_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram210_left 0 0 5 7 (-128712684135011) false).map Grid.toRows)
def box30328_28_gram211_left : Option (Grid 12) := box30328_28_gram211_leftRows.map Grid.ofRows
theorem box30328_28_gram211_left_eq : splitChild? row30328Orientation.signs box30328_28_gram210_left 0 0 5 7 (-128712684135011) false = box30328_28_gram211_left := by decide +kernel

def box30328_28_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram210_left 0 0 5 7 (-128712684135011) true).map Grid.toRows)
def box30328_28_gram211_right : Option (Grid 12) := box30328_28_gram211_rightRows.map Grid.ofRows
theorem box30328_28_gram211_right_eq : splitChild? row30328Orientation.signs box30328_28_gram210_left 0 0 5 7 (-128712684135011) true = box30328_28_gram211_right := by decide +kernel

theorem box30328_28_gram212_run : box30328_28_gram211_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram211_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram211_left

def box30328_28_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram211_left 0 0 0 5 (164053118406456) false).map Grid.toRows)
def box30328_28_gram212_left : Option (Grid 12) := box30328_28_gram212_leftRows.map Grid.ofRows
theorem box30328_28_gram212_left_eq : splitChild? row30328Orientation.signs box30328_28_gram211_left 0 0 0 5 (164053118406456) false = box30328_28_gram212_left := by decide +kernel

def box30328_28_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram211_left 0 0 0 5 (164053118406456) true).map Grid.toRows)
def box30328_28_gram212_right : Option (Grid 12) := box30328_28_gram212_rightRows.map Grid.ofRows
theorem box30328_28_gram212_right_eq : splitChild? row30328Orientation.signs box30328_28_gram211_left 0 0 0 5 (164053118406456) true = box30328_28_gram212_right := by decide +kernel

theorem box30328_28_gram213_run : box30328_28_gram212_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram212_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram212_left

def box30328_28_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram212_left 0 0 0 7 (73869947641292) false).map Grid.toRows)
def box30328_28_gram213_left : Option (Grid 12) := box30328_28_gram213_leftRows.map Grid.ofRows
theorem box30328_28_gram213_left_eq : splitChild? row30328Orientation.signs box30328_28_gram212_left 0 0 0 7 (73869947641292) false = box30328_28_gram213_left := by decide +kernel

def box30328_28_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram212_left 0 0 0 7 (73869947641292) true).map Grid.toRows)
def box30328_28_gram213_right : Option (Grid 12) := box30328_28_gram213_rightRows.map Grid.ofRows
theorem box30328_28_gram213_right_eq : splitChild? row30328Orientation.signs box30328_28_gram212_left 0 0 0 7 (73869947641292) true = box30328_28_gram213_right := by decide +kernel

theorem box30328_28_gram214_run : box30328_28_gram213_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram213_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram213_left

def box30328_28_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram213_left 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram214_left : Option (Grid 12) := box30328_28_gram214_leftRows.map Grid.ofRows
theorem box30328_28_gram214_left_eq : splitChild? row30328Orientation.signs box30328_28_gram213_left 0 0 5 7 (-168928693962025) false = box30328_28_gram214_left := by decide +kernel

def box30328_28_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram213_left 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram214_right : Option (Grid 12) := box30328_28_gram214_rightRows.map Grid.ofRows
theorem box30328_28_gram214_right_eq : splitChild? row30328Orientation.signs box30328_28_gram213_left 0 0 5 7 (-168928693962025) true = box30328_28_gram214_right := by decide +kernel

def box30328_28_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram214_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_28_gram215_run0 : Option (Grid 12) := box30328_28_gram215_run0Rows.map Grid.ofRows
theorem box30328_28_gram215_run0_eq : (box30328_28_gram214_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram215_run0 := by decide +kernel

theorem box30328_28_gram215_run : box30328_28_gram214_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram215_run0 :=
  box30328_28_gram215_run0_eq

def box30328_28_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram215_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
def box30328_28_gram215_left : Option (Grid 12) := box30328_28_gram215_leftRows.map Grid.ofRows
theorem box30328_28_gram215_left_eq : splitChild? row30328Orientation.signs box30328_28_gram215_run0 0 0 0 5 (141507325715165) false = box30328_28_gram215_left := by decide +kernel

def box30328_28_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram215_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
def box30328_28_gram215_right : Option (Grid 12) := box30328_28_gram215_rightRows.map Grid.ofRows
theorem box30328_28_gram215_right_eq : splitChild? row30328Orientation.signs box30328_28_gram215_run0 0 0 0 5 (141507325715165) true = box30328_28_gram215_right := by decide +kernel

theorem box30328_28_gram257_run : box30328_28_gram213_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram213_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram213_right

def box30328_28_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram213_right 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram257_left : Option (Grid 12) := box30328_28_gram257_leftRows.map Grid.ofRows
theorem box30328_28_gram257_left_eq : splitChild? row30328Orientation.signs box30328_28_gram213_right 0 0 5 7 (-168928693962025) false = box30328_28_gram257_left := by decide +kernel

def box30328_28_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram213_right 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram257_right : Option (Grid 12) := box30328_28_gram257_rightRows.map Grid.ofRows
theorem box30328_28_gram257_right_eq : splitChild? row30328Orientation.signs box30328_28_gram213_right 0 0 5 7 (-168928693962025) true = box30328_28_gram257_right := by decide +kernel

theorem box30328_28_gram258_run : box30328_28_gram257_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram257_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram257_left

def box30328_28_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram257_left 0 0 0 5 (141507325715165) false).map Grid.toRows)
def box30328_28_gram258_left : Option (Grid 12) := box30328_28_gram258_leftRows.map Grid.ofRows
theorem box30328_28_gram258_left_eq : splitChild? row30328Orientation.signs box30328_28_gram257_left 0 0 0 5 (141507325715165) false = box30328_28_gram258_left := by decide +kernel

def box30328_28_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram257_left 0 0 0 5 (141507325715165) true).map Grid.toRows)
def box30328_28_gram258_right : Option (Grid 12) := box30328_28_gram258_rightRows.map Grid.ofRows
theorem box30328_28_gram258_right_eq : splitChild? row30328Orientation.signs box30328_28_gram257_left 0 0 0 5 (141507325715165) true = box30328_28_gram258_right := by decide +kernel

theorem box30328_28_gram259_run : box30328_28_gram258_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram258_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram258_left

def box30328_28_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram258_left 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram259_left : Option (Grid 12) := box30328_28_gram259_leftRows.map Grid.ofRows
theorem box30328_28_gram259_left_eq : splitChild? row30328Orientation.signs box30328_28_gram258_left 0 0 0 7 (96415740332583) false = box30328_28_gram259_left := by decide +kernel

def box30328_28_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram258_left 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram259_right : Option (Grid 12) := box30328_28_gram259_rightRows.map Grid.ofRows
theorem box30328_28_gram259_right_eq : splitChild? row30328Orientation.signs box30328_28_gram258_left 0 0 0 7 (96415740332583) true = box30328_28_gram259_right := by decide +kernel

theorem box30328_28_gram260_run : box30328_28_gram259_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram259_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram259_left

def box30328_28_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram259_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
def box30328_28_gram260_left : Option (Grid 12) := box30328_28_gram260_leftRows.map Grid.ofRows
theorem box30328_28_gram260_left_eq : splitChild? row30328Orientation.signs box30328_28_gram259_left 0 0 5 7 (-189036698875532) false = box30328_28_gram260_left := by decide +kernel

def box30328_28_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram259_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
def box30328_28_gram260_right : Option (Grid 12) := box30328_28_gram260_rightRows.map Grid.ofRows
theorem box30328_28_gram260_right_eq : splitChild? row30328Orientation.signs box30328_28_gram259_left 0 0 5 7 (-189036698875532) true = box30328_28_gram260_right := by decide +kernel

def box30328_28_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram260_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_28_gram261_run0 : Option (Grid 12) := box30328_28_gram261_run0Rows.map Grid.ofRows
theorem box30328_28_gram261_run0_eq : (box30328_28_gram260_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram261_run0 := by decide +kernel

theorem box30328_28_gram261_run : box30328_28_gram260_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram261_run0 :=
  box30328_28_gram261_run0_eq

def box30328_28_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram261_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
def box30328_28_gram261_left : Option (Grid 12) := box30328_28_gram261_leftRows.map Grid.ofRows
theorem box30328_28_gram261_left_eq : splitChild? row30328Orientation.signs box30328_28_gram261_run0 0 0 0 5 (130234429369519) false = box30328_28_gram261_left := by decide +kernel

def box30328_28_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram261_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
def box30328_28_gram261_right : Option (Grid 12) := box30328_28_gram261_rightRows.map Grid.ofRows
theorem box30328_28_gram261_right_eq : splitChild? row30328Orientation.signs box30328_28_gram261_run0 0 0 0 5 (130234429369519) true = box30328_28_gram261_right := by decide +kernel

def box30328_28_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram259_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_28_gram299_run0 : Option (Grid 12) := box30328_28_gram299_run0Rows.map Grid.ofRows
theorem box30328_28_gram299_run0_eq : (box30328_28_gram259_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_28_gram299_run0 := by decide +kernel

theorem box30328_28_gram299_run : box30328_28_gram259_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_28_gram299_run0 :=
  box30328_28_gram299_run0_eq

def box30328_28_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram299_run0 0 0 5 7 (-189036698875532) false).map Grid.toRows)
def box30328_28_gram299_left : Option (Grid 12) := box30328_28_gram299_leftRows.map Grid.ofRows
theorem box30328_28_gram299_left_eq : splitChild? row30328Orientation.signs box30328_28_gram299_run0 0 0 5 7 (-189036698875532) false = box30328_28_gram299_left := by decide +kernel

def box30328_28_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram299_run0 0 0 5 7 (-189036698875532) true).map Grid.toRows)
def box30328_28_gram299_right : Option (Grid 12) := box30328_28_gram299_rightRows.map Grid.ofRows
theorem box30328_28_gram299_right_eq : splitChild? row30328Orientation.signs box30328_28_gram299_run0 0 0 5 7 (-189036698875532) true = box30328_28_gram299_right := by decide +kernel

def box30328_28_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram258_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_28_gram338_run0 : Option (Grid 12) := box30328_28_gram338_run0Rows.map Grid.ofRows
theorem box30328_28_gram338_run0_eq : (box30328_28_gram258_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_28_gram338_run0 := by decide +kernel

theorem box30328_28_gram338_run : box30328_28_gram258_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_28_gram338_run0 :=
  box30328_28_gram338_run0_eq

def box30328_28_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram338_left : Option (Grid 12) := box30328_28_gram338_leftRows.map Grid.ofRows
theorem box30328_28_gram338_left_eq : splitChild? row30328Orientation.signs box30328_28_gram338_run0 0 0 0 7 (96415740332583) false = box30328_28_gram338_left := by decide +kernel

def box30328_28_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram338_right : Option (Grid 12) := box30328_28_gram338_rightRows.map Grid.ofRows
theorem box30328_28_gram338_right_eq : splitChild? row30328Orientation.signs box30328_28_gram338_run0 0 0 0 7 (96415740332583) true = box30328_28_gram338_right := by decide +kernel

def box30328_28_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram257_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_28_gram369_run0 : Option (Grid 12) := box30328_28_gram369_run0Rows.map Grid.ofRows
theorem box30328_28_gram369_run0_eq : (box30328_28_gram257_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_28_gram369_run0 := by decide +kernel

theorem box30328_28_gram369_run : box30328_28_gram257_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_28_gram369_run0 :=
  box30328_28_gram369_run0_eq

def box30328_28_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram369_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
def box30328_28_gram369_left : Option (Grid 12) := box30328_28_gram369_leftRows.map Grid.ofRows
theorem box30328_28_gram369_left_eq : splitChild? row30328Orientation.signs box30328_28_gram369_run0 0 0 0 5 (141507325715165) false = box30328_28_gram369_left := by decide +kernel

def box30328_28_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram369_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
def box30328_28_gram369_right : Option (Grid 12) := box30328_28_gram369_rightRows.map Grid.ofRows
theorem box30328_28_gram369_right_eq : splitChild? row30328Orientation.signs box30328_28_gram369_run0 0 0 0 5 (141507325715165) true = box30328_28_gram369_right := by decide +kernel

def box30328_28_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram369_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_28_gram387_run0 : Option (Grid 12) := box30328_28_gram387_run0Rows.map Grid.ofRows
theorem box30328_28_gram387_run0_eq : (box30328_28_gram369_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram387_run0 := by decide +kernel

theorem box30328_28_gram387_run : box30328_28_gram369_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram387_run0 :=
  box30328_28_gram387_run0_eq

def box30328_28_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram387_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram387_left : Option (Grid 12) := box30328_28_gram387_leftRows.map Grid.ofRows
theorem box30328_28_gram387_left_eq : splitChild? row30328Orientation.signs box30328_28_gram387_run0 0 0 0 7 (96415740332583) false = box30328_28_gram387_left := by decide +kernel

def box30328_28_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram387_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram387_right : Option (Grid 12) := box30328_28_gram387_rightRows.map Grid.ofRows
theorem box30328_28_gram387_right_eq : splitChild? row30328Orientation.signs box30328_28_gram387_run0 0 0 0 7 (96415740332583) true = box30328_28_gram387_right := by decide +kernel

def box30328_28_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram387_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_28_gram395_run0 : Option (Grid 12) := box30328_28_gram395_run0Rows.map Grid.ofRows
theorem box30328_28_gram395_run0_eq : (box30328_28_gram387_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram395_run0 := by decide +kernel

theorem box30328_28_gram395_run : box30328_28_gram387_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram395_run0 :=
  box30328_28_gram395_run0_eq

def box30328_28_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram395_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
def box30328_28_gram395_left : Option (Grid 12) := box30328_28_gram395_leftRows.map Grid.ofRows
theorem box30328_28_gram395_left_eq : splitChild? row30328Orientation.signs box30328_28_gram395_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram395_left := by decide +kernel

def box30328_28_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram395_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
def box30328_28_gram395_right : Option (Grid 12) := box30328_28_gram395_rightRows.map Grid.ofRows
theorem box30328_28_gram395_right_eq : splitChild? row30328Orientation.signs box30328_28_gram395_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram395_right := by decide +kernel

theorem box30328_28_gram422_run : box30328_28_gram212_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram212_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram212_right

def box30328_28_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram212_right 0 0 0 7 (73869947641292) false).map Grid.toRows)
def box30328_28_gram422_left : Option (Grid 12) := box30328_28_gram422_leftRows.map Grid.ofRows
theorem box30328_28_gram422_left_eq : splitChild? row30328Orientation.signs box30328_28_gram212_right 0 0 0 7 (73869947641292) false = box30328_28_gram422_left := by decide +kernel

def box30328_28_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram212_right 0 0 0 7 (73869947641292) true).map Grid.toRows)
def box30328_28_gram422_right : Option (Grid 12) := box30328_28_gram422_rightRows.map Grid.ofRows
theorem box30328_28_gram422_right_eq : splitChild? row30328Orientation.signs box30328_28_gram212_right 0 0 0 7 (73869947641292) true = box30328_28_gram422_right := by decide +kernel

theorem box30328_28_gram423_run : box30328_28_gram422_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram422_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram422_left

def box30328_28_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram422_left 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram423_left : Option (Grid 12) := box30328_28_gram423_leftRows.map Grid.ofRows
theorem box30328_28_gram423_left_eq : splitChild? row30328Orientation.signs box30328_28_gram422_left 0 0 5 7 (-168928693962025) false = box30328_28_gram423_left := by decide +kernel

def box30328_28_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram422_left 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram423_right : Option (Grid 12) := box30328_28_gram423_rightRows.map Grid.ofRows
theorem box30328_28_gram423_right_eq : splitChild? row30328Orientation.signs box30328_28_gram422_left 0 0 5 7 (-168928693962025) true = box30328_28_gram423_right := by decide +kernel

def box30328_28_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram423_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_28_gram424_run0 : Option (Grid 12) := box30328_28_gram424_run0Rows.map Grid.ofRows
theorem box30328_28_gram424_run0_eq : (box30328_28_gram423_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram424_run0 := by decide +kernel

theorem box30328_28_gram424_run : box30328_28_gram423_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram424_run0 :=
  box30328_28_gram424_run0_eq

def box30328_28_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram424_run0 0 0 0 5 (186598911097747) false).map Grid.toRows)
def box30328_28_gram424_left : Option (Grid 12) := box30328_28_gram424_leftRows.map Grid.ofRows
theorem box30328_28_gram424_left_eq : splitChild? row30328Orientation.signs box30328_28_gram424_run0 0 0 0 5 (186598911097747) false = box30328_28_gram424_left := by decide +kernel

def box30328_28_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram424_run0 0 0 0 5 (186598911097747) true).map Grid.toRows)
def box30328_28_gram424_right : Option (Grid 12) := box30328_28_gram424_rightRows.map Grid.ofRows
theorem box30328_28_gram424_right_eq : splitChild? row30328Orientation.signs box30328_28_gram424_run0 0 0 0 5 (186598911097747) true = box30328_28_gram424_right := by decide +kernel

def box30328_28_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram424_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_28_gram425_run0 : Option (Grid 12) := box30328_28_gram425_run0Rows.map Grid.ofRows
theorem box30328_28_gram425_run0_eq : (box30328_28_gram424_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_28_gram425_run0 := by decide +kernel

theorem box30328_28_gram425_run : box30328_28_gram424_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_28_gram425_run0 :=
  box30328_28_gram425_run0_eq

def box30328_28_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram425_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
def box30328_28_gram425_left : Option (Grid 12) := box30328_28_gram425_leftRows.map Grid.ofRows
theorem box30328_28_gram425_left_eq : splitChild? row30328Orientation.signs box30328_28_gram425_run0 0 0 0 7 (51324154950001) false = box30328_28_gram425_left := by decide +kernel

def box30328_28_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram425_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
def box30328_28_gram425_right : Option (Grid 12) := box30328_28_gram425_rightRows.map Grid.ofRows
theorem box30328_28_gram425_right_eq : splitChild? row30328Orientation.signs box30328_28_gram425_run0 0 0 0 7 (51324154950001) true = box30328_28_gram425_right := by decide +kernel

def box30328_28_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram423_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_28_gram469_run0 : Option (Grid 12) := box30328_28_gram469_run0Rows.map Grid.ofRows
theorem box30328_28_gram469_run0_eq : (box30328_28_gram423_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_28_gram469_run0 := by decide +kernel

theorem box30328_28_gram469_run : box30328_28_gram423_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_28_gram469_run0 :=
  box30328_28_gram469_run0_eq

def box30328_28_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram469_run0 0 0 0 5 (186598911097747) false).map Grid.toRows)
def box30328_28_gram469_left : Option (Grid 12) := box30328_28_gram469_leftRows.map Grid.ofRows
theorem box30328_28_gram469_left_eq : splitChild? row30328Orientation.signs box30328_28_gram469_run0 0 0 0 5 (186598911097747) false = box30328_28_gram469_left := by decide +kernel

def box30328_28_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram469_run0 0 0 0 5 (186598911097747) true).map Grid.toRows)
def box30328_28_gram469_right : Option (Grid 12) := box30328_28_gram469_rightRows.map Grid.ofRows
theorem box30328_28_gram469_right_eq : splitChild? row30328Orientation.signs box30328_28_gram469_run0 0 0 0 5 (186598911097747) true = box30328_28_gram469_right := by decide +kernel

def box30328_28_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram469_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_28_gram481_run0 : Option (Grid 12) := box30328_28_gram481_run0Rows.map Grid.ofRows
theorem box30328_28_gram481_run0_eq : (box30328_28_gram469_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_28_gram481_run0 := by decide +kernel

theorem box30328_28_gram481_run : box30328_28_gram469_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_28_gram481_run0 :=
  box30328_28_gram481_run0_eq

def box30328_28_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram481_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
def box30328_28_gram481_left : Option (Grid 12) := box30328_28_gram481_leftRows.map Grid.ofRows
theorem box30328_28_gram481_left_eq : splitChild? row30328Orientation.signs box30328_28_gram481_run0 0 0 0 7 (51324154950001) false = box30328_28_gram481_left := by decide +kernel

def box30328_28_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram481_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
def box30328_28_gram481_right : Option (Grid 12) := box30328_28_gram481_rightRows.map Grid.ofRows
theorem box30328_28_gram481_right_eq : splitChild? row30328Orientation.signs box30328_28_gram481_run0 0 0 0 7 (51324154950001) true = box30328_28_gram481_right := by decide +kernel

theorem box30328_28_gram491_run : box30328_28_gram481_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram481_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram481_right

def box30328_28_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram481_right 0 0 5 7 (-148820689048518) false).map Grid.toRows)
def box30328_28_gram491_left : Option (Grid 12) := box30328_28_gram491_leftRows.map Grid.ofRows
theorem box30328_28_gram491_left_eq : splitChild? row30328Orientation.signs box30328_28_gram481_right 0 0 5 7 (-148820689048518) false = box30328_28_gram491_left := by decide +kernel

def box30328_28_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram481_right 0 0 5 7 (-148820689048518) true).map Grid.toRows)
def box30328_28_gram491_right : Option (Grid 12) := box30328_28_gram491_rightRows.map Grid.ofRows
theorem box30328_28_gram491_right_eq : splitChild? row30328Orientation.signs box30328_28_gram481_right 0 0 5 7 (-148820689048518) true = box30328_28_gram491_right := by decide +kernel

def box30328_28_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram491_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_28_gram492_run0 : Option (Grid 12) := box30328_28_gram492_run0Rows.map Grid.ofRows
theorem box30328_28_gram492_run0_eq : (box30328_28_gram491_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_28_gram492_run0 := by decide +kernel

theorem box30328_28_gram492_run : box30328_28_gram491_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_28_gram492_run0 :=
  box30328_28_gram492_run0_eq

def box30328_28_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram492_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
def box30328_28_gram492_left : Option (Grid 12) := box30328_28_gram492_leftRows.map Grid.ofRows
theorem box30328_28_gram492_left_eq : splitChild? row30328Orientation.signs box30328_28_gram492_run0 0 0 0 5 (197871807443393) false = box30328_28_gram492_left := by decide +kernel

def box30328_28_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram492_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
def box30328_28_gram492_right : Option (Grid 12) := box30328_28_gram492_rightRows.map Grid.ofRows
theorem box30328_28_gram492_right_eq : splitChild? row30328Orientation.signs box30328_28_gram492_run0 0 0 0 5 (197871807443393) true = box30328_28_gram492_right := by decide +kernel

def box30328_28_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram491_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75))).map Grid.toRows)
def box30328_28_gram505_run0 : Option (Grid 12) := box30328_28_gram505_run0Rows.map Grid.ofRows
theorem box30328_28_gram505_run0_eq : (box30328_28_gram491_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75)) = box30328_28_gram505_run0 := by decide +kernel

theorem box30328_28_gram505_run : box30328_28_gram491_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75) = box30328_28_gram505_run0 :=
  box30328_28_gram505_run0_eq

def box30328_28_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram505_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
def box30328_28_gram505_left : Option (Grid 12) := box30328_28_gram505_leftRows.map Grid.ofRows
theorem box30328_28_gram505_left_eq : splitChild? row30328Orientation.signs box30328_28_gram505_run0 0 0 0 5 (197871807443393) false = box30328_28_gram505_left := by decide +kernel

def box30328_28_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram505_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
def box30328_28_gram505_right : Option (Grid 12) := box30328_28_gram505_rightRows.map Grid.ofRows
theorem box30328_28_gram505_right_eq : splitChild? row30328Orientation.signs box30328_28_gram505_run0 0 0 0 5 (197871807443393) true = box30328_28_gram505_right := by decide +kernel

def box30328_28_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram422_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_28_gram520_run0 : Option (Grid 12) := box30328_28_gram520_run0Rows.map Grid.ofRows
theorem box30328_28_gram520_run0_eq : (box30328_28_gram422_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram520_run0 := by decide +kernel

theorem box30328_28_gram520_run : box30328_28_gram422_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram520_run0 :=
  box30328_28_gram520_run0_eq

def box30328_28_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_run0 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram520_left : Option (Grid 12) := box30328_28_gram520_leftRows.map Grid.ofRows
theorem box30328_28_gram520_left_eq : splitChild? row30328Orientation.signs box30328_28_gram520_run0 0 0 5 7 (-168928693962025) false = box30328_28_gram520_left := by decide +kernel

def box30328_28_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_run0 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram520_right : Option (Grid 12) := box30328_28_gram520_rightRows.map Grid.ofRows
theorem box30328_28_gram520_right_eq : splitChild? row30328Orientation.signs box30328_28_gram520_run0 0 0 5 7 (-168928693962025) true = box30328_28_gram520_right := by decide +kernel

theorem box30328_28_gram534_run : box30328_28_gram520_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram520_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram520_right

def box30328_28_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_right 0 0 0 5 (186598911097747) false).map Grid.toRows)
def box30328_28_gram534_left : Option (Grid 12) := box30328_28_gram534_leftRows.map Grid.ofRows
theorem box30328_28_gram534_left_eq : splitChild? row30328Orientation.signs box30328_28_gram520_right 0 0 0 5 (186598911097747) false = box30328_28_gram534_left := by decide +kernel

def box30328_28_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_right 0 0 0 5 (186598911097747) true).map Grid.toRows)
def box30328_28_gram534_right : Option (Grid 12) := box30328_28_gram534_rightRows.map Grid.ofRows
theorem box30328_28_gram534_right_eq : splitChild? row30328Orientation.signs box30328_28_gram520_right 0 0 0 5 (186598911097747) true = box30328_28_gram534_right := by decide +kernel

theorem box30328_28_gram535_run : box30328_28_gram534_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram534_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram534_left

def box30328_28_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram534_left 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram535_left : Option (Grid 12) := box30328_28_gram535_leftRows.map Grid.ofRows
theorem box30328_28_gram535_left_eq : splitChild? row30328Orientation.signs box30328_28_gram534_left 0 0 0 7 (96415740332583) false = box30328_28_gram535_left := by decide +kernel

def box30328_28_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram534_left 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram535_right : Option (Grid 12) := box30328_28_gram535_rightRows.map Grid.ofRows
theorem box30328_28_gram535_right_eq : splitChild? row30328Orientation.signs box30328_28_gram534_left 0 0 0 7 (96415740332583) true = box30328_28_gram535_right := by decide +kernel

theorem box30328_28_gram536_run : box30328_28_gram535_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram535_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram535_left

def box30328_28_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram535_left 0 0 5 7 (-148820689048518) false).map Grid.toRows)
def box30328_28_gram536_left : Option (Grid 12) := box30328_28_gram536_leftRows.map Grid.ofRows
theorem box30328_28_gram536_left_eq : splitChild? row30328Orientation.signs box30328_28_gram535_left 0 0 5 7 (-148820689048518) false = box30328_28_gram536_left := by decide +kernel

def box30328_28_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram535_left 0 0 5 7 (-148820689048518) true).map Grid.toRows)
def box30328_28_gram536_right : Option (Grid 12) := box30328_28_gram536_rightRows.map Grid.ofRows
theorem box30328_28_gram536_right_eq : splitChild? row30328Orientation.signs box30328_28_gram535_left 0 0 5 7 (-148820689048518) true = box30328_28_gram536_right := by decide +kernel

theorem box30328_28_gram580_run : box30328_28_gram534_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram534_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram534_right

def box30328_28_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram534_right 0 0 0 7 (96415740332583) false).map Grid.toRows)
def box30328_28_gram580_left : Option (Grid 12) := box30328_28_gram580_leftRows.map Grid.ofRows
theorem box30328_28_gram580_left_eq : splitChild? row30328Orientation.signs box30328_28_gram534_right 0 0 0 7 (96415740332583) false = box30328_28_gram580_left := by decide +kernel

def box30328_28_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram534_right 0 0 0 7 (96415740332583) true).map Grid.toRows)
def box30328_28_gram580_right : Option (Grid 12) := box30328_28_gram580_rightRows.map Grid.ofRows
theorem box30328_28_gram580_right_eq : splitChild? row30328Orientation.signs box30328_28_gram534_right 0 0 0 7 (96415740332583) true = box30328_28_gram580_right := by decide +kernel

theorem box30328_28_gram581_run : box30328_28_gram580_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram580_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram580_left

def box30328_28_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram580_left 0 0 5 7 (-148820689048518) false).map Grid.toRows)
def box30328_28_gram581_left : Option (Grid 12) := box30328_28_gram581_leftRows.map Grid.ofRows
theorem box30328_28_gram581_left_eq : splitChild? row30328Orientation.signs box30328_28_gram580_left 0 0 5 7 (-148820689048518) false = box30328_28_gram581_left := by decide +kernel

def box30328_28_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram580_left 0 0 5 7 (-148820689048518) true).map Grid.toRows)
def box30328_28_gram581_right : Option (Grid 12) := box30328_28_gram581_rightRows.map Grid.ofRows
theorem box30328_28_gram581_right_eq : splitChild? row30328Orientation.signs box30328_28_gram580_left 0 0 5 7 (-148820689048518) true = box30328_28_gram581_right := by decide +kernel

def box30328_28_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram581_right.bind (run row30328Orientation.signs 3 0xa6b7ba75b075))).map Grid.toRows)
def box30328_28_gram589_run0 : Option (Grid 12) := box30328_28_gram589_run0Rows.map Grid.ofRows
theorem box30328_28_gram589_run0_eq : (box30328_28_gram581_right.bind (run row30328Orientation.signs 3 0xa6b7ba75b075)) = box30328_28_gram589_run0 := by decide +kernel

theorem box30328_28_gram589_run : box30328_28_gram581_right.bind (run row30328Orientation.signs 3 0xa6b7ba75b075) = box30328_28_gram589_run0 :=
  box30328_28_gram589_run0_eq

def box30328_28_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram589_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
def box30328_28_gram589_left : Option (Grid 12) := box30328_28_gram589_leftRows.map Grid.ofRows
theorem box30328_28_gram589_left_eq : splitChild? row30328Orientation.signs box30328_28_gram589_run0 0 0 0 5 (197871807443393) false = box30328_28_gram589_left := by decide +kernel

def box30328_28_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram589_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
def box30328_28_gram589_right : Option (Grid 12) := box30328_28_gram589_rightRows.map Grid.ofRows
theorem box30328_28_gram589_right_eq : splitChild? row30328Orientation.signs box30328_28_gram589_run0 0 0 0 5 (197871807443393) true = box30328_28_gram589_right := by decide +kernel

def box30328_28_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram211_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
def box30328_28_gram613_run0 : Option (Grid 12) := box30328_28_gram613_run0Rows.map Grid.ofRows
theorem box30328_28_gram613_run0_eq : (box30328_28_gram211_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_28_gram613_run0 := by decide +kernel

theorem box30328_28_gram613_run : box30328_28_gram211_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_28_gram613_run0 :=
  box30328_28_gram613_run0_eq

def box30328_28_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram613_run0 0 0 0 5 (164053118406456) false).map Grid.toRows)
def box30328_28_gram613_left : Option (Grid 12) := box30328_28_gram613_leftRows.map Grid.ofRows
theorem box30328_28_gram613_left_eq : splitChild? row30328Orientation.signs box30328_28_gram613_run0 0 0 0 5 (164053118406456) false = box30328_28_gram613_left := by decide +kernel

def box30328_28_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram613_run0 0 0 0 5 (164053118406456) true).map Grid.toRows)
def box30328_28_gram613_right : Option (Grid 12) := box30328_28_gram613_rightRows.map Grid.ofRows
theorem box30328_28_gram613_right_eq : splitChild? row30328Orientation.signs box30328_28_gram613_run0 0 0 0 5 (164053118406456) true = box30328_28_gram613_right := by decide +kernel

def box30328_28_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram613_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
def box30328_28_gram625_run0 : Option (Grid 12) := box30328_28_gram625_run0Rows.map Grid.ofRows
theorem box30328_28_gram625_run0_eq : (box30328_28_gram613_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_28_gram625_run0 := by decide +kernel

theorem box30328_28_gram625_run : box30328_28_gram613_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_28_gram625_run0 :=
  box30328_28_gram625_run0_eq

def box30328_28_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram625_run0 0 0 0 7 (73869947641292) false).map Grid.toRows)
def box30328_28_gram625_left : Option (Grid 12) := box30328_28_gram625_leftRows.map Grid.ofRows
theorem box30328_28_gram625_left_eq : splitChild? row30328Orientation.signs box30328_28_gram625_run0 0 0 0 7 (73869947641292) false = box30328_28_gram625_left := by decide +kernel

def box30328_28_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram625_run0 0 0 0 7 (73869947641292) true).map Grid.toRows)
def box30328_28_gram625_right : Option (Grid 12) := box30328_28_gram625_rightRows.map Grid.ofRows
theorem box30328_28_gram625_right_eq : splitChild? row30328Orientation.signs box30328_28_gram625_run0 0 0 0 7 (73869947641292) true = box30328_28_gram625_right := by decide +kernel

def box30328_28_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram210_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_28_gram670_run0 : Option (Grid 12) := box30328_28_gram670_run0Rows.map Grid.ofRows
theorem box30328_28_gram670_run0_eq : (box30328_28_gram210_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_28_gram670_run0 := by decide +kernel

theorem box30328_28_gram670_run : box30328_28_gram210_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_28_gram670_run0 :=
  box30328_28_gram670_run0_eq

def box30328_28_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram670_run0 0 0 5 7 (-128712684135011) false).map Grid.toRows)
def box30328_28_gram670_left : Option (Grid 12) := box30328_28_gram670_leftRows.map Grid.ofRows
theorem box30328_28_gram670_left_eq : splitChild? row30328Orientation.signs box30328_28_gram670_run0 0 0 5 7 (-128712684135011) false = box30328_28_gram670_left := by decide +kernel

def box30328_28_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram670_run0 0 0 5 7 (-128712684135011) true).map Grid.toRows)
def box30328_28_gram670_right : Option (Grid 12) := box30328_28_gram670_rightRows.map Grid.ofRows
theorem box30328_28_gram670_right_eq : splitChild? row30328Orientation.signs box30328_28_gram670_run0 0 0 5 7 (-128712684135011) true = box30328_28_gram670_right := by decide +kernel

theorem box30328_28_gram671_run : box30328_28_gram670_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram670_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram670_left

def box30328_28_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram670_left 0 0 0 5 (164053118406456) false).map Grid.toRows)
def box30328_28_gram671_left : Option (Grid 12) := box30328_28_gram671_leftRows.map Grid.ofRows
theorem box30328_28_gram671_left_eq : splitChild? row30328Orientation.signs box30328_28_gram670_left 0 0 0 5 (164053118406456) false = box30328_28_gram671_left := by decide +kernel

def box30328_28_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram670_left 0 0 0 5 (164053118406456) true).map Grid.toRows)
def box30328_28_gram671_right : Option (Grid 12) := box30328_28_gram671_rightRows.map Grid.ofRows
theorem box30328_28_gram671_right_eq : splitChild? row30328Orientation.signs box30328_28_gram670_left 0 0 0 5 (164053118406456) true = box30328_28_gram671_right := by decide +kernel

theorem box30328_28_gram672_run : box30328_28_gram671_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram671_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram671_left

def box30328_28_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram671_left 0 0 0 7 (164053118406456) false).map Grid.toRows)
def box30328_28_gram672_left : Option (Grid 12) := box30328_28_gram672_leftRows.map Grid.ofRows
theorem box30328_28_gram672_left_eq : splitChild? row30328Orientation.signs box30328_28_gram671_left 0 0 0 7 (164053118406456) false = box30328_28_gram672_left := by decide +kernel

def box30328_28_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram671_left 0 0 0 7 (164053118406456) true).map Grid.toRows)
def box30328_28_gram672_right : Option (Grid 12) := box30328_28_gram672_rightRows.map Grid.ofRows
theorem box30328_28_gram672_right_eq : splitChild? row30328Orientation.signs box30328_28_gram671_left 0 0 0 7 (164053118406456) true = box30328_28_gram672_right := by decide +kernel

def box30328_28_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram672_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_28_gram673_run0 : Option (Grid 12) := box30328_28_gram673_run0Rows.map Grid.ofRows
theorem box30328_28_gram673_run0_eq : (box30328_28_gram672_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_28_gram673_run0 := by decide +kernel

theorem box30328_28_gram673_run : box30328_28_gram672_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_28_gram673_run0 :=
  box30328_28_gram673_run0_eq

def box30328_28_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram673_run0 0 0 5 7 (-168928693962025) false).map Grid.toRows)
def box30328_28_gram673_left : Option (Grid 12) := box30328_28_gram673_leftRows.map Grid.ofRows
theorem box30328_28_gram673_left_eq : splitChild? row30328Orientation.signs box30328_28_gram673_run0 0 0 5 7 (-168928693962025) false = box30328_28_gram673_left := by decide +kernel

def box30328_28_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram673_run0 0 0 5 7 (-168928693962025) true).map Grid.toRows)
def box30328_28_gram673_right : Option (Grid 12) := box30328_28_gram673_rightRows.map Grid.ofRows
theorem box30328_28_gram673_right_eq : splitChild? row30328Orientation.signs box30328_28_gram673_run0 0 0 5 7 (-168928693962025) true = box30328_28_gram673_right := by decide +kernel

def box30328_28_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram673_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
def box30328_28_gram685_run0 : Option (Grid 12) := box30328_28_gram685_run0Rows.map Grid.ofRows
theorem box30328_28_gram685_run0_eq : (box30328_28_gram673_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_28_gram685_run0 := by decide +kernel

theorem box30328_28_gram685_run : box30328_28_gram673_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_28_gram685_run0 :=
  box30328_28_gram685_run0_eq

def box30328_28_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram685_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
def box30328_28_gram685_left : Option (Grid 12) := box30328_28_gram685_leftRows.map Grid.ofRows
theorem box30328_28_gram685_left_eq : splitChild? row30328Orientation.signs box30328_28_gram685_run0 0 0 0 5 (141507325715165) false = box30328_28_gram685_left := by decide +kernel

def box30328_28_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram685_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
def box30328_28_gram685_right : Option (Grid 12) := box30328_28_gram685_rightRows.map Grid.ofRows
theorem box30328_28_gram685_right_eq : splitChild? row30328Orientation.signs box30328_28_gram685_run0 0 0 0 5 (141507325715165) true = box30328_28_gram685_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
