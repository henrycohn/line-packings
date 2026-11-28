module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_20_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (207482242207841, 207666960161307)))).map Grid.toRows)
def box30328_20_start : Option (Grid 12) := box30328_20_startRows.map Grid.ofRows
theorem box30328_20_start_eq : (some (angleStart row30328Pattern row30328Cuts (207482242207841, 207666960161307))) = box30328_20_start := by decide +kernel

def box30328_20_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_start.bind (run row30328Orientation.signs 3 0x65a254b16320))).map Grid.toRows)
def box30328_20_gram0_run0 : Option (Grid 12) := box30328_20_gram0_run0Rows.map Grid.ofRows
theorem box30328_20_gram0_run0_eq : (box30328_20_start.bind (run row30328Orientation.signs 3 0x65a254b16320)) = box30328_20_gram0_run0 := by decide +kernel

theorem box30328_20_gram0_run : box30328_20_start.bind (run row30328Orientation.signs 3 0x65a254b16320) = box30328_20_gram0_run0 :=
  box30328_20_gram0_run0_eq

def box30328_20_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram0_run0 0 0 0 5 (116036339512778) false).map Grid.toRows)
def box30328_20_gram0_left : Option (Grid 12) := box30328_20_gram0_leftRows.map Grid.ofRows
theorem box30328_20_gram0_left_eq : splitChild? row30328Orientation.signs box30328_20_gram0_run0 0 0 0 5 (116036339512778) false = box30328_20_gram0_left := by decide +kernel

def box30328_20_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram0_run0 0 0 0 5 (116036339512778) true).map Grid.toRows)
def box30328_20_gram0_right : Option (Grid 12) := box30328_20_gram0_rightRows.map Grid.ofRows
theorem box30328_20_gram0_right_eq : splitChild? row30328Orientation.signs box30328_20_gram0_run0 0 0 0 5 (116036339512778) true = box30328_20_gram0_right := by decide +kernel

def box30328_20_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_20_gram1_run0 : Option (Grid 12) := box30328_20_gram1_run0Rows.map Grid.ofRows
theorem box30328_20_gram1_run0_eq : (box30328_20_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_20_gram1_run0 := by decide +kernel

theorem box30328_20_gram1_run : box30328_20_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_20_gram1_run0 :=
  box30328_20_gram1_run0_eq

def box30328_20_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram1_run0 0 0 0 7 (116036339512778) false).map Grid.toRows)
def box30328_20_gram1_left : Option (Grid 12) := box30328_20_gram1_leftRows.map Grid.ofRows
theorem box30328_20_gram1_left_eq : splitChild? row30328Orientation.signs box30328_20_gram1_run0 0 0 0 7 (116036339512778) false = box30328_20_gram1_left := by decide +kernel

def box30328_20_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram1_run0 0 0 0 7 (116036339512778) true).map Grid.toRows)
def box30328_20_gram1_right : Option (Grid 12) := box30328_20_gram1_rightRows.map Grid.ofRows
theorem box30328_20_gram1_right_eq : splitChild? row30328Orientation.signs box30328_20_gram1_run0 0 0 0 7 (116036339512778) true = box30328_20_gram1_right := by decide +kernel

theorem box30328_20_gram2_run : box30328_20_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram1_left

def box30328_20_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram1_left 0 0 5 7 (-123123266916333) false).map Grid.toRows)
def box30328_20_gram2_left : Option (Grid 12) := box30328_20_gram2_leftRows.map Grid.ofRows
theorem box30328_20_gram2_left_eq : splitChild? row30328Orientation.signs box30328_20_gram1_left 0 0 5 7 (-123123266916333) false = box30328_20_gram2_left := by decide +kernel

def box30328_20_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram1_left 0 0 5 7 (-123123266916333) true).map Grid.toRows)
def box30328_20_gram2_right : Option (Grid 12) := box30328_20_gram2_rightRows.map Grid.ofRows
theorem box30328_20_gram2_right_eq : splitChild? row30328Orientation.signs box30328_20_gram1_left 0 0 5 7 (-123123266916333) true = box30328_20_gram2_right := by decide +kernel

theorem box30328_20_gram3_run : box30328_20_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram2_left

def box30328_20_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram2_left 0 0 0 5 (70221029188514) false).map Grid.toRows)
def box30328_20_gram3_left : Option (Grid 12) := box30328_20_gram3_leftRows.map Grid.ofRows
theorem box30328_20_gram3_left_eq : splitChild? row30328Orientation.signs box30328_20_gram2_left 0 0 0 5 (70221029188514) false = box30328_20_gram3_left := by decide +kernel

def box30328_20_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram2_left 0 0 0 5 (70221029188514) true).map Grid.toRows)
def box30328_20_gram3_right : Option (Grid 12) := box30328_20_gram3_rightRows.map Grid.ofRows
theorem box30328_20_gram3_right_eq : splitChild? row30328Orientation.signs box30328_20_gram2_left 0 0 0 5 (70221029188514) true = box30328_20_gram3_right := by decide +kernel

def box30328_20_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_20_gram5_run0 : Option (Grid 12) := box30328_20_gram5_run0Rows.map Grid.ofRows
theorem box30328_20_gram5_run0_eq : (box30328_20_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_20_gram5_run0 := by decide +kernel

theorem box30328_20_gram5_run : box30328_20_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_20_gram5_run0 :=
  box30328_20_gram5_run0_eq

def box30328_20_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram5_run0 0 0 0 7 (70221029188514) false).map Grid.toRows)
def box30328_20_gram5_left : Option (Grid 12) := box30328_20_gram5_leftRows.map Grid.ofRows
theorem box30328_20_gram5_left_eq : splitChild? row30328Orientation.signs box30328_20_gram5_run0 0 0 0 7 (70221029188514) false = box30328_20_gram5_left := by decide +kernel

def box30328_20_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram5_run0 0 0 0 7 (70221029188514) true).map Grid.toRows)
def box30328_20_gram5_right : Option (Grid 12) := box30328_20_gram5_rightRows.map Grid.ofRows
theorem box30328_20_gram5_right_eq : splitChild? row30328Orientation.signs box30328_20_gram5_run0 0 0 0 7 (70221029188514) true = box30328_20_gram5_right := by decide +kernel

def box30328_20_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_20_gram9_run0 : Option (Grid 12) := box30328_20_gram9_run0Rows.map Grid.ofRows
theorem box30328_20_gram9_run0_eq : (box30328_20_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_20_gram9_run0 := by decide +kernel

theorem box30328_20_gram9_run : box30328_20_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_20_gram9_run0 :=
  box30328_20_gram9_run0_eq

def box30328_20_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram9_run0 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram9_left : Option (Grid 12) := box30328_20_gram9_leftRows.map Grid.ofRows
theorem box30328_20_gram9_left_eq : splitChild? row30328Orientation.signs box30328_20_gram9_run0 0 0 5 7 (-165395113538820) false = box30328_20_gram9_left := by decide +kernel

def box30328_20_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram9_run0 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram9_right : Option (Grid 12) := box30328_20_gram9_rightRows.map Grid.ofRows
theorem box30328_20_gram9_right_eq : splitChild? row30328Orientation.signs box30328_20_gram9_run0 0 0 5 7 (-165395113538820) true = box30328_20_gram9_right := by decide +kernel

def box30328_20_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram9_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_20_gram10_run0 : Option (Grid 12) := box30328_20_gram10_run0Rows.map Grid.ofRows
theorem box30328_20_gram10_run0_eq : (box30328_20_gram9_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_20_gram10_run0 := by decide +kernel

theorem box30328_20_gram10_run : box30328_20_gram9_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_20_gram10_run0 :=
  box30328_20_gram10_run0_eq

def box30328_20_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram10_run0 0 0 0 5 (93128684350646) false).map Grid.toRows)
def box30328_20_gram10_left : Option (Grid 12) := box30328_20_gram10_leftRows.map Grid.ofRows
theorem box30328_20_gram10_left_eq : splitChild? row30328Orientation.signs box30328_20_gram10_run0 0 0 0 5 (93128684350646) false = box30328_20_gram10_left := by decide +kernel

def box30328_20_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram10_run0 0 0 0 5 (93128684350646) true).map Grid.toRows)
def box30328_20_gram10_right : Option (Grid 12) := box30328_20_gram10_rightRows.map Grid.ofRows
theorem box30328_20_gram10_right_eq : splitChild? row30328Orientation.signs box30328_20_gram10_run0 0 0 0 5 (93128684350646) true = box30328_20_gram10_right := by decide +kernel

def box30328_20_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_20_gram73_run0 : Option (Grid 12) := box30328_20_gram73_run0Rows.map Grid.ofRows
theorem box30328_20_gram73_run0_eq : (box30328_20_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_20_gram73_run0 := by decide +kernel

theorem box30328_20_gram73_run : box30328_20_gram1_right.bind (run row30328Orientation.signs 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_20_gram73_run0 :=
  box30328_20_gram73_run0_eq

def box30328_20_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram73_run0 0 0 5 7 (-123123266916333) false).map Grid.toRows)
def box30328_20_gram73_left : Option (Grid 12) := box30328_20_gram73_leftRows.map Grid.ofRows
theorem box30328_20_gram73_left_eq : splitChild? row30328Orientation.signs box30328_20_gram73_run0 0 0 5 7 (-123123266916333) false = box30328_20_gram73_left := by decide +kernel

def box30328_20_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram73_run0 0 0 5 7 (-123123266916333) true).map Grid.toRows)
def box30328_20_gram73_right : Option (Grid 12) := box30328_20_gram73_rightRows.map Grid.ofRows
theorem box30328_20_gram73_right_eq : splitChild? row30328Orientation.signs box30328_20_gram73_run0 0 0 5 7 (-123123266916333) true = box30328_20_gram73_right := by decide +kernel

theorem box30328_20_gram74_run : box30328_20_gram73_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram73_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram73_left

def box30328_20_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram73_left 0 0 0 7 (161851649837042) false).map Grid.toRows)
def box30328_20_gram74_left : Option (Grid 12) := box30328_20_gram74_leftRows.map Grid.ofRows
theorem box30328_20_gram74_left_eq : splitChild? row30328Orientation.signs box30328_20_gram73_left 0 0 0 7 (161851649837042) false = box30328_20_gram74_left := by decide +kernel

def box30328_20_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram73_left 0 0 0 7 (161851649837042) true).map Grid.toRows)
def box30328_20_gram74_right : Option (Grid 12) := box30328_20_gram74_rightRows.map Grid.ofRows
theorem box30328_20_gram74_right_eq : splitChild? row30328Orientation.signs box30328_20_gram73_left 0 0 0 7 (161851649837042) true = box30328_20_gram74_right := by decide +kernel

def box30328_20_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram74_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_20_gram75_run0 : Option (Grid 12) := box30328_20_gram75_run0Rows.map Grid.ofRows
theorem box30328_20_gram75_run0_eq : (box30328_20_gram74_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_20_gram75_run0 := by decide +kernel

theorem box30328_20_gram75_run : box30328_20_gram74_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_20_gram75_run0 :=
  box30328_20_gram75_run0_eq

def box30328_20_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram75_run0 0 0 0 5 (70221029188514) false).map Grid.toRows)
def box30328_20_gram75_left : Option (Grid 12) := box30328_20_gram75_leftRows.map Grid.ofRows
theorem box30328_20_gram75_left_eq : splitChild? row30328Orientation.signs box30328_20_gram75_run0 0 0 0 5 (70221029188514) false = box30328_20_gram75_left := by decide +kernel

def box30328_20_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram75_run0 0 0 0 5 (70221029188514) true).map Grid.toRows)
def box30328_20_gram75_right : Option (Grid 12) := box30328_20_gram75_rightRows.map Grid.ofRows
theorem box30328_20_gram75_right_eq : splitChild? row30328Orientation.signs box30328_20_gram75_run0 0 0 0 5 (70221029188514) true = box30328_20_gram75_right := by decide +kernel

theorem box30328_20_gram77_run : box30328_20_gram75_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram75_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram75_right

def box30328_20_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram75_right 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram77_left : Option (Grid 12) := box30328_20_gram77_leftRows.map Grid.ofRows
theorem box30328_20_gram77_left_eq : splitChild? row30328Orientation.signs box30328_20_gram75_right 0 0 5 7 (-165395113538820) false = box30328_20_gram77_left := by decide +kernel

def box30328_20_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram75_right 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram77_right : Option (Grid 12) := box30328_20_gram77_rightRows.map Grid.ofRows
theorem box30328_20_gram77_right_eq : splitChild? row30328Orientation.signs box30328_20_gram75_right 0 0 5 7 (-165395113538820) true = box30328_20_gram77_right := by decide +kernel

def box30328_20_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram0_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_20_gram132_run0 : Option (Grid 12) := box30328_20_gram132_run0Rows.map Grid.ofRows
theorem box30328_20_gram132_run0_eq : (box30328_20_gram0_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_20_gram132_run0 := by decide +kernel

theorem box30328_20_gram132_run : box30328_20_gram0_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_20_gram132_run0 :=
  box30328_20_gram132_run0_eq

def box30328_20_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram132_run0 0 0 0 7 (116036339512778) false).map Grid.toRows)
def box30328_20_gram132_left : Option (Grid 12) := box30328_20_gram132_leftRows.map Grid.ofRows
theorem box30328_20_gram132_left_eq : splitChild? row30328Orientation.signs box30328_20_gram132_run0 0 0 0 7 (116036339512778) false = box30328_20_gram132_left := by decide +kernel

def box30328_20_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram132_run0 0 0 0 7 (116036339512778) true).map Grid.toRows)
def box30328_20_gram132_right : Option (Grid 12) := box30328_20_gram132_rightRows.map Grid.ofRows
theorem box30328_20_gram132_right_eq : splitChild? row30328Orientation.signs box30328_20_gram132_run0 0 0 0 7 (116036339512778) true = box30328_20_gram132_right := by decide +kernel

theorem box30328_20_gram133_run : box30328_20_gram132_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram132_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram132_left

def box30328_20_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram132_left 0 0 5 7 (-123123266916333) false).map Grid.toRows)
def box30328_20_gram133_left : Option (Grid 12) := box30328_20_gram133_leftRows.map Grid.ofRows
theorem box30328_20_gram133_left_eq : splitChild? row30328Orientation.signs box30328_20_gram132_left 0 0 5 7 (-123123266916333) false = box30328_20_gram133_left := by decide +kernel

def box30328_20_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram132_left 0 0 5 7 (-123123266916333) true).map Grid.toRows)
def box30328_20_gram133_right : Option (Grid 12) := box30328_20_gram133_rightRows.map Grid.ofRows
theorem box30328_20_gram133_right_eq : splitChild? row30328Orientation.signs box30328_20_gram132_left 0 0 5 7 (-123123266916333) true = box30328_20_gram133_right := by decide +kernel

theorem box30328_20_gram134_run : box30328_20_gram133_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram133_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram133_left

def box30328_20_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram133_left 0 0 0 5 (161851649837042) false).map Grid.toRows)
def box30328_20_gram134_left : Option (Grid 12) := box30328_20_gram134_leftRows.map Grid.ofRows
theorem box30328_20_gram134_left_eq : splitChild? row30328Orientation.signs box30328_20_gram133_left 0 0 0 5 (161851649837042) false = box30328_20_gram134_left := by decide +kernel

def box30328_20_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram133_left 0 0 0 5 (161851649837042) true).map Grid.toRows)
def box30328_20_gram134_right : Option (Grid 12) := box30328_20_gram134_rightRows.map Grid.ofRows
theorem box30328_20_gram134_right_eq : splitChild? row30328Orientation.signs box30328_20_gram133_left 0 0 0 5 (161851649837042) true = box30328_20_gram134_right := by decide +kernel

theorem box30328_20_gram135_run : box30328_20_gram134_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram134_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram134_left

def box30328_20_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram134_left 0 0 0 7 (70221029188514) false).map Grid.toRows)
def box30328_20_gram135_left : Option (Grid 12) := box30328_20_gram135_leftRows.map Grid.ofRows
theorem box30328_20_gram135_left_eq : splitChild? row30328Orientation.signs box30328_20_gram134_left 0 0 0 7 (70221029188514) false = box30328_20_gram135_left := by decide +kernel

def box30328_20_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram134_left 0 0 0 7 (70221029188514) true).map Grid.toRows)
def box30328_20_gram135_right : Option (Grid 12) := box30328_20_gram135_rightRows.map Grid.ofRows
theorem box30328_20_gram135_right_eq : splitChild? row30328Orientation.signs box30328_20_gram134_left 0 0 0 7 (70221029188514) true = box30328_20_gram135_right := by decide +kernel

theorem box30328_20_gram151_run : box30328_20_gram135_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram135_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram135_right

def box30328_20_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram135_right 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram151_left : Option (Grid 12) := box30328_20_gram151_leftRows.map Grid.ofRows
theorem box30328_20_gram151_left_eq : splitChild? row30328Orientation.signs box30328_20_gram135_right 0 0 5 7 (-165395113538820) false = box30328_20_gram151_left := by decide +kernel

def box30328_20_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram135_right 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram151_right : Option (Grid 12) := box30328_20_gram151_rightRows.map Grid.ofRows
theorem box30328_20_gram151_right_eq : splitChild? row30328Orientation.signs box30328_20_gram135_right 0 0 5 7 (-165395113538820) true = box30328_20_gram151_right := by decide +kernel

def box30328_20_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram151_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_20_gram152_run0 : Option (Grid 12) := box30328_20_gram152_run0Rows.map Grid.ofRows
theorem box30328_20_gram152_run0_eq : (box30328_20_gram151_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_20_gram152_run0 := by decide +kernel

theorem box30328_20_gram152_run : box30328_20_gram151_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_20_gram152_run0 :=
  box30328_20_gram152_run0_eq

def box30328_20_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram152_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
def box30328_20_gram152_left : Option (Grid 12) := box30328_20_gram152_leftRows.map Grid.ofRows
theorem box30328_20_gram152_left_eq : splitChild? row30328Orientation.signs box30328_20_gram152_run0 0 0 0 5 (138943994674910) false = box30328_20_gram152_left := by decide +kernel

def box30328_20_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram152_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
def box30328_20_gram152_right : Option (Grid 12) := box30328_20_gram152_rightRows.map Grid.ofRows
theorem box30328_20_gram152_right_eq : splitChild? row30328Orientation.signs box30328_20_gram152_run0 0 0 0 5 (138943994674910) true = box30328_20_gram152_right := by decide +kernel

def box30328_20_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram152_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_20_gram153_run0 : Option (Grid 12) := box30328_20_gram153_run0Rows.map Grid.ofRows
theorem box30328_20_gram153_run0_eq : (box30328_20_gram152_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram153_run0 := by decide +kernel

theorem box30328_20_gram153_run : box30328_20_gram152_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram153_run0 :=
  box30328_20_gram153_run0_eq

def box30328_20_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram153_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
def box30328_20_gram153_left : Option (Grid 12) := box30328_20_gram153_leftRows.map Grid.ofRows
theorem box30328_20_gram153_left_eq : splitChild? row30328Orientation.signs box30328_20_gram153_run0 0 0 0 7 (93128684350646) false = box30328_20_gram153_left := by decide +kernel

def box30328_20_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram153_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
def box30328_20_gram153_right : Option (Grid 12) := box30328_20_gram153_rightRows.map Grid.ofRows
theorem box30328_20_gram153_right_eq : splitChild? row30328Orientation.signs box30328_20_gram153_run0 0 0 0 7 (93128684350646) true = box30328_20_gram153_right := by decide +kernel

theorem box30328_20_gram219_run : box30328_20_gram151_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram151_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram151_right

def box30328_20_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram151_right 0 0 0 5 (138943994674910) false).map Grid.toRows)
def box30328_20_gram219_left : Option (Grid 12) := box30328_20_gram219_leftRows.map Grid.ofRows
theorem box30328_20_gram219_left_eq : splitChild? row30328Orientation.signs box30328_20_gram151_right 0 0 0 5 (138943994674910) false = box30328_20_gram219_left := by decide +kernel

def box30328_20_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram151_right 0 0 0 5 (138943994674910) true).map Grid.toRows)
def box30328_20_gram219_right : Option (Grid 12) := box30328_20_gram219_rightRows.map Grid.ofRows
theorem box30328_20_gram219_right_eq : splitChild? row30328Orientation.signs box30328_20_gram151_right 0 0 0 5 (138943994674910) true = box30328_20_gram219_right := by decide +kernel

theorem box30328_20_gram252_run : box30328_20_gram134_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram134_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram134_right

def box30328_20_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram134_right 0 0 0 7 (70221029188514) false).map Grid.toRows)
def box30328_20_gram252_left : Option (Grid 12) := box30328_20_gram252_leftRows.map Grid.ofRows
theorem box30328_20_gram252_left_eq : splitChild? row30328Orientation.signs box30328_20_gram134_right 0 0 0 7 (70221029188514) false = box30328_20_gram252_left := by decide +kernel

def box30328_20_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram134_right 0 0 0 7 (70221029188514) true).map Grid.toRows)
def box30328_20_gram252_right : Option (Grid 12) := box30328_20_gram252_rightRows.map Grid.ofRows
theorem box30328_20_gram252_right_eq : splitChild? row30328Orientation.signs box30328_20_gram134_right 0 0 0 7 (70221029188514) true = box30328_20_gram252_right := by decide +kernel

theorem box30328_20_gram253_run : box30328_20_gram252_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram252_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram252_left

def box30328_20_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram252_left 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram253_left : Option (Grid 12) := box30328_20_gram253_leftRows.map Grid.ofRows
theorem box30328_20_gram253_left_eq : splitChild? row30328Orientation.signs box30328_20_gram252_left 0 0 5 7 (-165395113538820) false = box30328_20_gram253_left := by decide +kernel

def box30328_20_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram252_left 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram253_right : Option (Grid 12) := box30328_20_gram253_rightRows.map Grid.ofRows
theorem box30328_20_gram253_right_eq : splitChild? row30328Orientation.signs box30328_20_gram252_left 0 0 5 7 (-165395113538820) true = box30328_20_gram253_right := by decide +kernel

def box30328_20_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram253_left.bind (run row30328Orientation.signs 4 0xa051a1b5b2a5ba75))).map Grid.toRows)
def box30328_20_gram254_run0 : Option (Grid 12) := box30328_20_gram254_run0Rows.map Grid.ofRows
theorem box30328_20_gram254_run0_eq : (box30328_20_gram253_left.bind (run row30328Orientation.signs 4 0xa051a1b5b2a5ba75)) = box30328_20_gram254_run0 := by decide +kernel

theorem box30328_20_gram254_run : box30328_20_gram253_left.bind (run row30328Orientation.signs 4 0xa051a1b5b2a5ba75) = box30328_20_gram254_run0 :=
  box30328_20_gram254_run0_eq

def box30328_20_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram254_run0 0 0 0 5 (184759304999174) false).map Grid.toRows)
def box30328_20_gram254_left : Option (Grid 12) := box30328_20_gram254_leftRows.map Grid.ofRows
theorem box30328_20_gram254_left_eq : splitChild? row30328Orientation.signs box30328_20_gram254_run0 0 0 0 5 (184759304999174) false = box30328_20_gram254_left := by decide +kernel

def box30328_20_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram254_run0 0 0 0 5 (184759304999174) true).map Grid.toRows)
def box30328_20_gram254_right : Option (Grid 12) := box30328_20_gram254_rightRows.map Grid.ofRows
theorem box30328_20_gram254_right_eq : splitChild? row30328Orientation.signs box30328_20_gram254_run0 0 0 0 5 (184759304999174) true = box30328_20_gram254_right := by decide +kernel

theorem box30328_20_gram281_run : box30328_20_gram253_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram253_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram253_right

def box30328_20_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram253_right 0 0 0 5 (184759304999174) false).map Grid.toRows)
def box30328_20_gram281_left : Option (Grid 12) := box30328_20_gram281_leftRows.map Grid.ofRows
theorem box30328_20_gram281_left_eq : splitChild? row30328Orientation.signs box30328_20_gram253_right 0 0 0 5 (184759304999174) false = box30328_20_gram281_left := by decide +kernel

def box30328_20_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram253_right 0 0 0 5 (184759304999174) true).map Grid.toRows)
def box30328_20_gram281_right : Option (Grid 12) := box30328_20_gram281_rightRows.map Grid.ofRows
theorem box30328_20_gram281_right_eq : splitChild? row30328Orientation.signs box30328_20_gram253_right 0 0 0 5 (184759304999174) true = box30328_20_gram281_right := by decide +kernel

def box30328_20_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram281_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150))).map Grid.toRows)
def box30328_20_gram289_run0 : Option (Grid 12) := box30328_20_gram289_run0Rows.map Grid.ofRows
theorem box30328_20_gram289_run0_eq : (box30328_20_gram281_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150)) = box30328_20_gram289_run0 := by decide +kernel

theorem box30328_20_gram289_run : box30328_20_gram281_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150) = box30328_20_gram289_run0 :=
  box30328_20_gram289_run0_eq

def box30328_20_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram289_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
def box30328_20_gram289_left : Option (Grid 12) := box30328_20_gram289_leftRows.map Grid.ofRows
theorem box30328_20_gram289_left_eq : splitChild? row30328Orientation.signs box30328_20_gram289_run0 0 0 0 7 (47313374026382) false = box30328_20_gram289_left := by decide +kernel

def box30328_20_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram289_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
def box30328_20_gram289_right : Option (Grid 12) := box30328_20_gram289_rightRows.map Grid.ofRows
theorem box30328_20_gram289_right_eq : splitChild? row30328Orientation.signs box30328_20_gram289_run0 0 0 0 7 (47313374026382) true = box30328_20_gram289_right := by decide +kernel

def box30328_20_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram252_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_20_gram308_run0 : Option (Grid 12) := box30328_20_gram308_run0Rows.map Grid.ofRows
theorem box30328_20_gram308_run0_eq : (box30328_20_gram252_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_20_gram308_run0 := by decide +kernel

theorem box30328_20_gram308_run : box30328_20_gram252_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_20_gram308_run0 :=
  box30328_20_gram308_run0_eq

def box30328_20_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_run0 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram308_left : Option (Grid 12) := box30328_20_gram308_leftRows.map Grid.ofRows
theorem box30328_20_gram308_left_eq : splitChild? row30328Orientation.signs box30328_20_gram308_run0 0 0 5 7 (-165395113538820) false = box30328_20_gram308_left := by decide +kernel

def box30328_20_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_run0 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram308_right : Option (Grid 12) := box30328_20_gram308_rightRows.map Grid.ofRows
theorem box30328_20_gram308_right_eq : splitChild? row30328Orientation.signs box30328_20_gram308_run0 0 0 5 7 (-165395113538820) true = box30328_20_gram308_right := by decide +kernel

theorem box30328_20_gram322_run : box30328_20_gram308_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram308_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram308_right

def box30328_20_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_right 0 0 0 5 (184759304999174) false).map Grid.toRows)
def box30328_20_gram322_left : Option (Grid 12) := box30328_20_gram322_leftRows.map Grid.ofRows
theorem box30328_20_gram322_left_eq : splitChild? row30328Orientation.signs box30328_20_gram308_right 0 0 0 5 (184759304999174) false = box30328_20_gram322_left := by decide +kernel

def box30328_20_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram308_right 0 0 0 5 (184759304999174) true).map Grid.toRows)
def box30328_20_gram322_right : Option (Grid 12) := box30328_20_gram322_rightRows.map Grid.ofRows
theorem box30328_20_gram322_right_eq : splitChild? row30328Orientation.signs box30328_20_gram308_right 0 0 0 5 (184759304999174) true = box30328_20_gram322_right := by decide +kernel

theorem box30328_20_gram323_run : box30328_20_gram322_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram322_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram322_left

def box30328_20_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram322_left 0 0 0 7 (93128684350646) false).map Grid.toRows)
def box30328_20_gram323_left : Option (Grid 12) := box30328_20_gram323_leftRows.map Grid.ofRows
theorem box30328_20_gram323_left_eq : splitChild? row30328Orientation.signs box30328_20_gram322_left 0 0 0 7 (93128684350646) false = box30328_20_gram323_left := by decide +kernel

def box30328_20_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram322_left 0 0 0 7 (93128684350646) true).map Grid.toRows)
def box30328_20_gram323_right : Option (Grid 12) := box30328_20_gram323_rightRows.map Grid.ofRows
theorem box30328_20_gram323_right_eq : splitChild? row30328Orientation.signs box30328_20_gram322_left 0 0 0 7 (93128684350646) true = box30328_20_gram323_right := by decide +kernel

theorem box30328_20_gram352_run : box30328_20_gram322_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram322_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram322_right

def box30328_20_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram322_right 0 0 0 7 (93128684350646) false).map Grid.toRows)
def box30328_20_gram352_left : Option (Grid 12) := box30328_20_gram352_leftRows.map Grid.ofRows
theorem box30328_20_gram352_left_eq : splitChild? row30328Orientation.signs box30328_20_gram322_right 0 0 0 7 (93128684350646) false = box30328_20_gram352_left := by decide +kernel

def box30328_20_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram322_right 0 0 0 7 (93128684350646) true).map Grid.toRows)
def box30328_20_gram352_right : Option (Grid 12) := box30328_20_gram352_rightRows.map Grid.ofRows
theorem box30328_20_gram352_right_eq : splitChild? row30328Orientation.signs box30328_20_gram322_right 0 0 0 7 (93128684350646) true = box30328_20_gram352_right := by decide +kernel

theorem box30328_20_gram353_run : box30328_20_gram352_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram352_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram352_left

def box30328_20_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram352_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
def box30328_20_gram353_left : Option (Grid 12) := box30328_20_gram353_leftRows.map Grid.ofRows
theorem box30328_20_gram353_left_eq : splitChild? row30328Orientation.signs box30328_20_gram352_left 0 0 5 7 (-144259190227577) false = box30328_20_gram353_left := by decide +kernel

def box30328_20_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram352_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
def box30328_20_gram353_right : Option (Grid 12) := box30328_20_gram353_rightRows.map Grid.ofRows
theorem box30328_20_gram353_right_eq : splitChild? row30328Orientation.signs box30328_20_gram352_left 0 0 5 7 (-144259190227577) true = box30328_20_gram353_right := by decide +kernel

def box30328_20_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram132_right.bind (run row30328Orientation.signs 15 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_20_gram418_run0 : Option (Grid 12) := box30328_20_gram418_run0Rows.map Grid.ofRows
theorem box30328_20_gram418_run0_eq : (box30328_20_gram132_right.bind (run row30328Orientation.signs 15 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_20_gram418_run0 := by decide +kernel

theorem box30328_20_gram418_run : box30328_20_gram132_right.bind (run row30328Orientation.signs 15 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_20_gram418_run0 :=
  box30328_20_gram418_run0_eq

def box30328_20_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram418_run0 0 0 5 7 (-123123266916333) false).map Grid.toRows)
def box30328_20_gram418_left : Option (Grid 12) := box30328_20_gram418_leftRows.map Grid.ofRows
theorem box30328_20_gram418_left_eq : splitChild? row30328Orientation.signs box30328_20_gram418_run0 0 0 5 7 (-123123266916333) false = box30328_20_gram418_left := by decide +kernel

def box30328_20_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram418_run0 0 0 5 7 (-123123266916333) true).map Grid.toRows)
def box30328_20_gram418_right : Option (Grid 12) := box30328_20_gram418_rightRows.map Grid.ofRows
theorem box30328_20_gram418_right_eq : splitChild? row30328Orientation.signs box30328_20_gram418_run0 0 0 5 7 (-123123266916333) true = box30328_20_gram418_right := by decide +kernel

theorem box30328_20_gram419_run : box30328_20_gram418_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram418_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram418_left

def box30328_20_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram418_left 0 0 0 5 (161851649837042) false).map Grid.toRows)
def box30328_20_gram419_left : Option (Grid 12) := box30328_20_gram419_leftRows.map Grid.ofRows
theorem box30328_20_gram419_left_eq : splitChild? row30328Orientation.signs box30328_20_gram418_left 0 0 0 5 (161851649837042) false = box30328_20_gram419_left := by decide +kernel

def box30328_20_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram418_left 0 0 0 5 (161851649837042) true).map Grid.toRows)
def box30328_20_gram419_right : Option (Grid 12) := box30328_20_gram419_rightRows.map Grid.ofRows
theorem box30328_20_gram419_right_eq : splitChild? row30328Orientation.signs box30328_20_gram418_left 0 0 0 5 (161851649837042) true = box30328_20_gram419_right := by decide +kernel

theorem box30328_20_gram420_run : box30328_20_gram419_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram419_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram419_left

def box30328_20_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram419_left 0 0 0 7 (161851649837042) false).map Grid.toRows)
def box30328_20_gram420_left : Option (Grid 12) := box30328_20_gram420_leftRows.map Grid.ofRows
theorem box30328_20_gram420_left_eq : splitChild? row30328Orientation.signs box30328_20_gram419_left 0 0 0 7 (161851649837042) false = box30328_20_gram420_left := by decide +kernel

def box30328_20_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram419_left 0 0 0 7 (161851649837042) true).map Grid.toRows)
def box30328_20_gram420_right : Option (Grid 12) := box30328_20_gram420_rightRows.map Grid.ofRows
theorem box30328_20_gram420_right_eq : splitChild? row30328Orientation.signs box30328_20_gram419_left 0 0 0 7 (161851649837042) true = box30328_20_gram420_right := by decide +kernel

def box30328_20_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram420_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_20_gram421_run0 : Option (Grid 12) := box30328_20_gram421_run0Rows.map Grid.ofRows
theorem box30328_20_gram421_run0_eq : (box30328_20_gram420_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_20_gram421_run0 := by decide +kernel

theorem box30328_20_gram421_run : box30328_20_gram420_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_20_gram421_run0 :=
  box30328_20_gram421_run0_eq

def box30328_20_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram421_run0 0 0 5 7 (-165395113538820) false).map Grid.toRows)
def box30328_20_gram421_left : Option (Grid 12) := box30328_20_gram421_leftRows.map Grid.ofRows
theorem box30328_20_gram421_left_eq : splitChild? row30328Orientation.signs box30328_20_gram421_run0 0 0 5 7 (-165395113538820) false = box30328_20_gram421_left := by decide +kernel

def box30328_20_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram421_run0 0 0 5 7 (-165395113538820) true).map Grid.toRows)
def box30328_20_gram421_right : Option (Grid 12) := box30328_20_gram421_rightRows.map Grid.ofRows
theorem box30328_20_gram421_right_eq : splitChild? row30328Orientation.signs box30328_20_gram421_run0 0 0 5 7 (-165395113538820) true = box30328_20_gram421_right := by decide +kernel

def box30328_20_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram421_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_20_gram439_run0 : Option (Grid 12) := box30328_20_gram439_run0Rows.map Grid.ofRows
theorem box30328_20_gram439_run0_eq : (box30328_20_gram421_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_20_gram439_run0 := by decide +kernel

theorem box30328_20_gram439_run : box30328_20_gram421_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_20_gram439_run0 :=
  box30328_20_gram439_run0_eq

def box30328_20_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram439_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
def box30328_20_gram439_left : Option (Grid 12) := box30328_20_gram439_leftRows.map Grid.ofRows
theorem box30328_20_gram439_left_eq : splitChild? row30328Orientation.signs box30328_20_gram439_run0 0 0 0 5 (138943994674910) false = box30328_20_gram439_left := by decide +kernel

def box30328_20_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram439_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
def box30328_20_gram439_right : Option (Grid 12) := box30328_20_gram439_rightRows.map Grid.ofRows
theorem box30328_20_gram439_right_eq : splitChild? row30328Orientation.signs box30328_20_gram439_run0 0 0 0 5 (138943994674910) true = box30328_20_gram439_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
