module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206004498580110, 206189216533576)))).map Grid.toRows)
def box30328_12_start : Option (Grid 12) := box30328_12_startRows.map Grid.ofRows
theorem box30328_12_start_eq : (some (angleStart row30328Pattern row30328Cuts (206004498580110, 206189216533576))) = box30328_12_start := by decide +kernel

def box30328_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_12_gram0_run0 : Option (Grid 12) := box30328_12_gram0_run0Rows.map Grid.ofRows
theorem box30328_12_gram0_run0_eq : (box30328_12_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_12_gram0_run0 := by decide +kernel

theorem box30328_12_gram0_run : box30328_12_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_12_gram0_run0 :=
  box30328_12_gram0_run0_eq

def box30328_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram0_run0 0 0 0 5 (113126662309777) false).map Grid.toRows)
def box30328_12_gram0_left : Option (Grid 12) := box30328_12_gram0_leftRows.map Grid.ofRows
theorem box30328_12_gram0_left_eq : splitChild? row30328Orientation.signs box30328_12_gram0_run0 0 0 0 5 (113126662309777) false = box30328_12_gram0_left := by decide +kernel

def box30328_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram0_run0 0 0 0 5 (113126662309777) true).map Grid.toRows)
def box30328_12_gram0_right : Option (Grid 12) := box30328_12_gram0_rightRows.map Grid.ofRows
theorem box30328_12_gram0_right_eq : splitChild? row30328Orientation.signs box30328_12_gram0_run0 0 0 0 5 (113126662309777) true = box30328_12_gram0_right := by decide +kernel

def box30328_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_12_gram1_run0 : Option (Grid 12) := box30328_12_gram1_run0Rows.map Grid.ofRows
theorem box30328_12_gram1_run0_eq : (box30328_12_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_12_gram1_run0 := by decide +kernel

theorem box30328_12_gram1_run : box30328_12_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_12_gram1_run0 :=
  box30328_12_gram1_run0_eq

def box30328_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram1_run0 0 0 0 7 (113126662309777) false).map Grid.toRows)
def box30328_12_gram1_left : Option (Grid 12) := box30328_12_gram1_leftRows.map Grid.ofRows
theorem box30328_12_gram1_left_eq : splitChild? row30328Orientation.signs box30328_12_gram1_run0 0 0 0 7 (113126662309777) false = box30328_12_gram1_left := by decide +kernel

def box30328_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram1_run0 0 0 0 7 (113126662309777) true).map Grid.toRows)
def box30328_12_gram1_right : Option (Grid 12) := box30328_12_gram1_rightRows.map Grid.ofRows
theorem box30328_12_gram1_right_eq : splitChild? row30328Orientation.signs box30328_12_gram1_run0 0 0 0 7 (113126662309777) true = box30328_12_gram1_right := by decide +kernel

theorem box30328_12_gram2_run : box30328_12_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram1_left

def box30328_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram1_left 0 0 5 7 (-118009748988715) false).map Grid.toRows)
def box30328_12_gram2_left : Option (Grid 12) := box30328_12_gram2_leftRows.map Grid.ofRows
theorem box30328_12_gram2_left_eq : splitChild? row30328Orientation.signs box30328_12_gram1_left 0 0 5 7 (-118009748988715) false = box30328_12_gram2_left := by decide +kernel

def box30328_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram1_left 0 0 5 7 (-118009748988715) true).map Grid.toRows)
def box30328_12_gram2_right : Option (Grid 12) := box30328_12_gram2_rightRows.map Grid.ofRows
theorem box30328_12_gram2_right_eq : splitChild? row30328Orientation.signs box30328_12_gram1_left 0 0 5 7 (-118009748988715) true = box30328_12_gram2_right := by decide +kernel

theorem box30328_12_gram3_run : box30328_12_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram2_left

def box30328_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram2_left 0 0 0 5 (66595385197877) false).map Grid.toRows)
def box30328_12_gram3_left : Option (Grid 12) := box30328_12_gram3_leftRows.map Grid.ofRows
theorem box30328_12_gram3_left_eq : splitChild? row30328Orientation.signs box30328_12_gram2_left 0 0 0 5 (66595385197877) false = box30328_12_gram3_left := by decide +kernel

def box30328_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram2_left 0 0 0 5 (66595385197877) true).map Grid.toRows)
def box30328_12_gram3_right : Option (Grid 12) := box30328_12_gram3_rightRows.map Grid.ofRows
theorem box30328_12_gram3_right_eq : splitChild? row30328Orientation.signs box30328_12_gram2_left 0 0 0 5 (66595385197877) true = box30328_12_gram3_right := by decide +kernel

def box30328_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_12_gram49_run0 : Option (Grid 12) := box30328_12_gram49_run0Rows.map Grid.ofRows
theorem box30328_12_gram49_run0_eq : (box30328_12_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_12_gram49_run0 := by decide +kernel

theorem box30328_12_gram49_run : box30328_12_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_12_gram49_run0 :=
  box30328_12_gram49_run0_eq

def box30328_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram49_run0 0 0 5 7 (-118009748988715) false).map Grid.toRows)
def box30328_12_gram49_left : Option (Grid 12) := box30328_12_gram49_leftRows.map Grid.ofRows
theorem box30328_12_gram49_left_eq : splitChild? row30328Orientation.signs box30328_12_gram49_run0 0 0 5 7 (-118009748988715) false = box30328_12_gram49_left := by decide +kernel

def box30328_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram49_run0 0 0 5 7 (-118009748988715) true).map Grid.toRows)
def box30328_12_gram49_right : Option (Grid 12) := box30328_12_gram49_rightRows.map Grid.ofRows
theorem box30328_12_gram49_right_eq : splitChild? row30328Orientation.signs box30328_12_gram49_run0 0 0 5 7 (-118009748988715) true = box30328_12_gram49_right := by decide +kernel

def box30328_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram0_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_12_gram96_run0 : Option (Grid 12) := box30328_12_gram96_run0Rows.map Grid.ofRows
theorem box30328_12_gram96_run0_eq : (box30328_12_gram0_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_12_gram96_run0 := by decide +kernel

theorem box30328_12_gram96_run : box30328_12_gram0_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_12_gram96_run0 :=
  box30328_12_gram96_run0_eq

def box30328_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram96_run0 0 0 0 7 (113126662309777) false).map Grid.toRows)
def box30328_12_gram96_left : Option (Grid 12) := box30328_12_gram96_leftRows.map Grid.ofRows
theorem box30328_12_gram96_left_eq : splitChild? row30328Orientation.signs box30328_12_gram96_run0 0 0 0 7 (113126662309777) false = box30328_12_gram96_left := by decide +kernel

def box30328_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram96_run0 0 0 0 7 (113126662309777) true).map Grid.toRows)
def box30328_12_gram96_right : Option (Grid 12) := box30328_12_gram96_rightRows.map Grid.ofRows
theorem box30328_12_gram96_right_eq : splitChild? row30328Orientation.signs box30328_12_gram96_run0 0 0 0 7 (113126662309777) true = box30328_12_gram96_right := by decide +kernel

theorem box30328_12_gram97_run : box30328_12_gram96_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram96_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram96_left

def box30328_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram96_left 0 0 5 7 (-118009748988715) false).map Grid.toRows)
def box30328_12_gram97_left : Option (Grid 12) := box30328_12_gram97_leftRows.map Grid.ofRows
theorem box30328_12_gram97_left_eq : splitChild? row30328Orientation.signs box30328_12_gram96_left 0 0 5 7 (-118009748988715) false = box30328_12_gram97_left := by decide +kernel

def box30328_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram96_left 0 0 5 7 (-118009748988715) true).map Grid.toRows)
def box30328_12_gram97_right : Option (Grid 12) := box30328_12_gram97_rightRows.map Grid.ofRows
theorem box30328_12_gram97_right_eq : splitChild? row30328Orientation.signs box30328_12_gram96_left 0 0 5 7 (-118009748988715) true = box30328_12_gram97_right := by decide +kernel

theorem box30328_12_gram98_run : box30328_12_gram97_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram97_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram97_left

def box30328_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram97_left 0 0 0 5 (159657939421676) false).map Grid.toRows)
def box30328_12_gram98_left : Option (Grid 12) := box30328_12_gram98_leftRows.map Grid.ofRows
theorem box30328_12_gram98_left_eq : splitChild? row30328Orientation.signs box30328_12_gram97_left 0 0 0 5 (159657939421676) false = box30328_12_gram98_left := by decide +kernel

def box30328_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram97_left 0 0 0 5 (159657939421676) true).map Grid.toRows)
def box30328_12_gram98_right : Option (Grid 12) := box30328_12_gram98_rightRows.map Grid.ofRows
theorem box30328_12_gram98_right_eq : splitChild? row30328Orientation.signs box30328_12_gram97_left 0 0 0 5 (159657939421676) true = box30328_12_gram98_right := by decide +kernel

def box30328_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram98_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_12_gram99_run0 : Option (Grid 12) := box30328_12_gram99_run0Rows.map Grid.ofRows
theorem box30328_12_gram99_run0_eq : (box30328_12_gram98_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram99_run0 := by decide +kernel

theorem box30328_12_gram99_run : box30328_12_gram98_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram99_run0 :=
  box30328_12_gram99_run0_eq

def box30328_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_run0 0 0 0 7 (66595385197877) false).map Grid.toRows)
def box30328_12_gram99_left : Option (Grid 12) := box30328_12_gram99_leftRows.map Grid.ofRows
theorem box30328_12_gram99_left_eq : splitChild? row30328Orientation.signs box30328_12_gram99_run0 0 0 0 7 (66595385197877) false = box30328_12_gram99_left := by decide +kernel

def box30328_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_run0 0 0 0 7 (66595385197877) true).map Grid.toRows)
def box30328_12_gram99_right : Option (Grid 12) := box30328_12_gram99_rightRows.map Grid.ofRows
theorem box30328_12_gram99_right_eq : splitChild? row30328Orientation.signs box30328_12_gram99_run0 0 0 0 7 (66595385197877) true = box30328_12_gram99_right := by decide +kernel

theorem box30328_12_gram111_run : box30328_12_gram99_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram99_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram99_right

def box30328_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_right 0 0 5 7 (-162099482761146) false).map Grid.toRows)
def box30328_12_gram111_left : Option (Grid 12) := box30328_12_gram111_leftRows.map Grid.ofRows
theorem box30328_12_gram111_left_eq : splitChild? row30328Orientation.signs box30328_12_gram99_right 0 0 5 7 (-162099482761146) false = box30328_12_gram111_left := by decide +kernel

def box30328_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_right 0 0 5 7 (-162099482761146) true).map Grid.toRows)
def box30328_12_gram111_right : Option (Grid 12) := box30328_12_gram111_rightRows.map Grid.ofRows
theorem box30328_12_gram111_right_eq : splitChild? row30328Orientation.signs box30328_12_gram99_right 0 0 5 7 (-162099482761146) true = box30328_12_gram111_right := by decide +kernel

def box30328_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram111_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_12_gram112_run0 : Option (Grid 12) := box30328_12_gram112_run0Rows.map Grid.ofRows
theorem box30328_12_gram112_run0_eq : (box30328_12_gram111_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_12_gram112_run0 := by decide +kernel

theorem box30328_12_gram112_run : box30328_12_gram111_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_12_gram112_run0 :=
  box30328_12_gram112_run0_eq

def box30328_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram112_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
def box30328_12_gram112_left : Option (Grid 12) := box30328_12_gram112_leftRows.map Grid.ofRows
theorem box30328_12_gram112_left_eq : splitChild? row30328Orientation.signs box30328_12_gram112_run0 0 0 0 7 (89861023753827) false = box30328_12_gram112_left := by decide +kernel

def box30328_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram112_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
def box30328_12_gram112_right : Option (Grid 12) := box30328_12_gram112_rightRows.map Grid.ofRows
theorem box30328_12_gram112_right_eq : splitChild? row30328Orientation.signs box30328_12_gram112_run0 0 0 0 7 (89861023753827) true = box30328_12_gram112_right := by decide +kernel

def box30328_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram112_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_12_gram124_run0 : Option (Grid 12) := box30328_12_gram124_run0Rows.map Grid.ofRows
theorem box30328_12_gram124_run0_eq : (box30328_12_gram112_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_12_gram124_run0 := by decide +kernel

theorem box30328_12_gram124_run : box30328_12_gram112_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_12_gram124_run0 :=
  box30328_12_gram124_run0_eq

def box30328_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram124_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
def box30328_12_gram124_left : Option (Grid 12) := box30328_12_gram124_leftRows.map Grid.ofRows
theorem box30328_12_gram124_left_eq : splitChild? row30328Orientation.signs box30328_12_gram124_run0 0 0 0 5 (136392300865726) false = box30328_12_gram124_left := by decide +kernel

def box30328_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram124_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
def box30328_12_gram124_right : Option (Grid 12) := box30328_12_gram124_rightRows.map Grid.ofRows
theorem box30328_12_gram124_right_eq : splitChild? row30328Orientation.signs box30328_12_gram124_run0 0 0 0 5 (136392300865726) true = box30328_12_gram124_right := by decide +kernel

theorem box30328_12_gram176_run : box30328_12_gram98_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram98_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram98_right

def box30328_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram98_right 0 0 0 7 (66595385197877) false).map Grid.toRows)
def box30328_12_gram176_left : Option (Grid 12) := box30328_12_gram176_leftRows.map Grid.ofRows
theorem box30328_12_gram176_left_eq : splitChild? row30328Orientation.signs box30328_12_gram98_right 0 0 0 7 (66595385197877) false = box30328_12_gram176_left := by decide +kernel

def box30328_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram98_right 0 0 0 7 (66595385197877) true).map Grid.toRows)
def box30328_12_gram176_right : Option (Grid 12) := box30328_12_gram176_rightRows.map Grid.ofRows
theorem box30328_12_gram176_right_eq : splitChild? row30328Orientation.signs box30328_12_gram98_right 0 0 0 7 (66595385197877) true = box30328_12_gram176_right := by decide +kernel

theorem box30328_12_gram177_run : box30328_12_gram176_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram176_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram176_left

def box30328_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram176_left 0 0 5 7 (-162099482761146) false).map Grid.toRows)
def box30328_12_gram177_left : Option (Grid 12) := box30328_12_gram177_leftRows.map Grid.ofRows
theorem box30328_12_gram177_left_eq : splitChild? row30328Orientation.signs box30328_12_gram176_left 0 0 5 7 (-162099482761146) false = box30328_12_gram177_left := by decide +kernel

def box30328_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram176_left 0 0 5 7 (-162099482761146) true).map Grid.toRows)
def box30328_12_gram177_right : Option (Grid 12) := box30328_12_gram177_rightRows.map Grid.ofRows
theorem box30328_12_gram177_right_eq : splitChild? row30328Orientation.signs box30328_12_gram176_left 0 0 5 7 (-162099482761146) true = box30328_12_gram177_right := by decide +kernel

def box30328_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram176_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_12_gram210_run0 : Option (Grid 12) := box30328_12_gram210_run0Rows.map Grid.ofRows
theorem box30328_12_gram210_run0_eq : (box30328_12_gram176_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_12_gram210_run0 := by decide +kernel

theorem box30328_12_gram210_run : box30328_12_gram176_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_12_gram210_run0 :=
  box30328_12_gram210_run0_eq

def box30328_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram210_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
def box30328_12_gram210_left : Option (Grid 12) := box30328_12_gram210_leftRows.map Grid.ofRows
theorem box30328_12_gram210_left_eq : splitChild? row30328Orientation.signs box30328_12_gram210_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram210_left := by decide +kernel

def box30328_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram210_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
def box30328_12_gram210_right : Option (Grid 12) := box30328_12_gram210_rightRows.map Grid.ofRows
theorem box30328_12_gram210_right_eq : splitChild? row30328Orientation.signs box30328_12_gram210_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram210_right := by decide +kernel

theorem box30328_12_gram232_run : box30328_12_gram210_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram210_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram210_right

def box30328_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram210_right 0 0 0 5 (182923577977626) false).map Grid.toRows)
def box30328_12_gram232_left : Option (Grid 12) := box30328_12_gram232_leftRows.map Grid.ofRows
theorem box30328_12_gram232_left_eq : splitChild? row30328Orientation.signs box30328_12_gram210_right 0 0 0 5 (182923577977626) false = box30328_12_gram232_left := by decide +kernel

def box30328_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram210_right 0 0 0 5 (182923577977626) true).map Grid.toRows)
def box30328_12_gram232_right : Option (Grid 12) := box30328_12_gram232_rightRows.map Grid.ofRows
theorem box30328_12_gram232_right_eq : splitChild? row30328Orientation.signs box30328_12_gram210_right 0 0 0 5 (182923577977626) true = box30328_12_gram232_right := by decide +kernel

def box30328_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram232_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_12_gram254_run0 : Option (Grid 12) := box30328_12_gram254_run0Rows.map Grid.ofRows
theorem box30328_12_gram254_run0_eq : (box30328_12_gram232_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_12_gram254_run0 := by decide +kernel

theorem box30328_12_gram254_run : box30328_12_gram232_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_12_gram254_run0 :=
  box30328_12_gram254_run0_eq

def box30328_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram254_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
def box30328_12_gram254_left : Option (Grid 12) := box30328_12_gram254_leftRows.map Grid.ofRows
theorem box30328_12_gram254_left_eq : splitChild? row30328Orientation.signs box30328_12_gram254_run0 0 0 0 7 (89861023753827) false = box30328_12_gram254_left := by decide +kernel

def box30328_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram254_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
def box30328_12_gram254_right : Option (Grid 12) := box30328_12_gram254_rightRows.map Grid.ofRows
theorem box30328_12_gram254_right_eq : splitChild? row30328Orientation.signs box30328_12_gram254_run0 0 0 0 7 (89861023753827) true = box30328_12_gram254_right := by decide +kernel

def box30328_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram96_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_12_gram300_run0 : Option (Grid 12) := box30328_12_gram300_run0Rows.map Grid.ofRows
theorem box30328_12_gram300_run0_eq : (box30328_12_gram96_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_12_gram300_run0 := by decide +kernel

theorem box30328_12_gram300_run : box30328_12_gram96_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_12_gram300_run0 :=
  box30328_12_gram300_run0_eq

def box30328_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram300_run0 0 0 5 7 (-118009748988715) false).map Grid.toRows)
def box30328_12_gram300_left : Option (Grid 12) := box30328_12_gram300_leftRows.map Grid.ofRows
theorem box30328_12_gram300_left_eq : splitChild? row30328Orientation.signs box30328_12_gram300_run0 0 0 5 7 (-118009748988715) false = box30328_12_gram300_left := by decide +kernel

def box30328_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram300_run0 0 0 5 7 (-118009748988715) true).map Grid.toRows)
def box30328_12_gram300_right : Option (Grid 12) := box30328_12_gram300_rightRows.map Grid.ofRows
theorem box30328_12_gram300_right_eq : splitChild? row30328Orientation.signs box30328_12_gram300_run0 0 0 5 7 (-118009748988715) true = box30328_12_gram300_right := by decide +kernel

def box30328_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram300_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_12_gram301_run0 : Option (Grid 12) := box30328_12_gram301_run0Rows.map Grid.ofRows
theorem box30328_12_gram301_run0_eq : (box30328_12_gram300_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_12_gram301_run0 := by decide +kernel

theorem box30328_12_gram301_run : box30328_12_gram300_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_12_gram301_run0 :=
  box30328_12_gram301_run0_eq

def box30328_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_run0 0 0 0 5 (159657939421676) false).map Grid.toRows)
def box30328_12_gram301_left : Option (Grid 12) := box30328_12_gram301_leftRows.map Grid.ofRows
theorem box30328_12_gram301_left_eq : splitChild? row30328Orientation.signs box30328_12_gram301_run0 0 0 0 5 (159657939421676) false = box30328_12_gram301_left := by decide +kernel

def box30328_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_run0 0 0 0 5 (159657939421676) true).map Grid.toRows)
def box30328_12_gram301_right : Option (Grid 12) := box30328_12_gram301_rightRows.map Grid.ofRows
theorem box30328_12_gram301_right_eq : splitChild? row30328Orientation.signs box30328_12_gram301_run0 0 0 0 5 (159657939421676) true = box30328_12_gram301_right := by decide +kernel

theorem box30328_12_gram302_run : box30328_12_gram301_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram301_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram301_left

def box30328_12_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_left 0 0 0 7 (159657939421676) false).map Grid.toRows)
def box30328_12_gram302_left : Option (Grid 12) := box30328_12_gram302_leftRows.map Grid.ofRows
theorem box30328_12_gram302_left_eq : splitChild? row30328Orientation.signs box30328_12_gram301_left 0 0 0 7 (159657939421676) false = box30328_12_gram302_left := by decide +kernel

def box30328_12_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_left 0 0 0 7 (159657939421676) true).map Grid.toRows)
def box30328_12_gram302_right : Option (Grid 12) := box30328_12_gram302_rightRows.map Grid.ofRows
theorem box30328_12_gram302_right_eq : splitChild? row30328Orientation.signs box30328_12_gram301_left 0 0 0 7 (159657939421676) true = box30328_12_gram302_right := by decide +kernel

def box30328_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram302_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_12_gram303_run0 : Option (Grid 12) := box30328_12_gram303_run0Rows.map Grid.ofRows
theorem box30328_12_gram303_run0_eq : (box30328_12_gram302_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_12_gram303_run0 := by decide +kernel

theorem box30328_12_gram303_run : box30328_12_gram302_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_12_gram303_run0 :=
  box30328_12_gram303_run0_eq

def box30328_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram303_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
def box30328_12_gram303_left : Option (Grid 12) := box30328_12_gram303_leftRows.map Grid.ofRows
theorem box30328_12_gram303_left_eq : splitChild? row30328Orientation.signs box30328_12_gram303_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram303_left := by decide +kernel

def box30328_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram303_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
def box30328_12_gram303_right : Option (Grid 12) := box30328_12_gram303_rightRows.map Grid.ofRows
theorem box30328_12_gram303_right_eq : splitChild? row30328Orientation.signs box30328_12_gram303_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram303_right := by decide +kernel

def box30328_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram303_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_12_gram319_run0 : Option (Grid 12) := box30328_12_gram319_run0Rows.map Grid.ofRows
theorem box30328_12_gram319_run0_eq : (box30328_12_gram303_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_12_gram319_run0 := by decide +kernel

theorem box30328_12_gram319_run : box30328_12_gram303_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_12_gram319_run0 :=
  box30328_12_gram319_run0_eq

def box30328_12_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram319_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
def box30328_12_gram319_left : Option (Grid 12) := box30328_12_gram319_leftRows.map Grid.ofRows
theorem box30328_12_gram319_left_eq : splitChild? row30328Orientation.signs box30328_12_gram319_run0 0 0 0 5 (136392300865726) false = box30328_12_gram319_left := by decide +kernel

def box30328_12_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram319_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
def box30328_12_gram319_right : Option (Grid 12) := box30328_12_gram319_rightRows.map Grid.ofRows
theorem box30328_12_gram319_right_eq : splitChild? row30328Orientation.signs box30328_12_gram319_run0 0 0 0 5 (136392300865726) true = box30328_12_gram319_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
