module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30498_13_start : Option (Grid 12) := box30498_13_startRows.map Grid.ofRows
theorem box30498_13_start_eq : (some (angleStart row30498Pattern row30498Cuts (208590549928640, 208959985835573))) = box30498_13_start := by decide +kernel

def box30498_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082))).map Grid.toRows)
def box30498_13_gram0_run0 : Option (Grid 12) := box30498_13_gram0_run0Rows.map Grid.ofRows
theorem box30498_13_gram0_run0_eq : (box30498_13_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082)) = box30498_13_gram0_run0 := by decide +kernel

theorem box30498_13_gram0_run : box30498_13_start.bind (run row30498Orientation.signs 4 0x5497a397a2866082) = box30498_13_gram0_run0 :=
  box30498_13_gram0_run0_eq

def box30498_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram0_run0 0 0 2 10 (-115210183657350) false).map Grid.toRows)
def box30498_13_gram0_left : Option (Grid 12) := box30498_13_gram0_leftRows.map Grid.ofRows
theorem box30498_13_gram0_left_eq : splitChild? row30498Orientation.signs box30498_13_gram0_run0 0 0 2 10 (-115210183657350) false = box30498_13_gram0_left := by decide +kernel

def box30498_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram0_run0 0 0 2 10 (-115210183657350) true).map Grid.toRows)
def box30498_13_gram0_right : Option (Grid 12) := box30498_13_gram0_rightRows.map Grid.ofRows
theorem box30498_13_gram0_right_eq : splitChild? row30498Orientation.signs box30498_13_gram0_run0 0 0 2 10 (-115210183657350) true = box30498_13_gram0_right := by decide +kernel

def box30498_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_13_gram2_run0 : Option (Grid 12) := box30498_13_gram2_run0Rows.map Grid.ofRows
theorem box30498_13_gram2_run0_eq : (box30498_13_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_13_gram2_run0 := by decide +kernel

theorem box30498_13_gram2_run : box30498_13_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_13_gram2_run0 :=
  box30498_13_gram2_run0_eq

def box30498_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram2_run0 0 0 5 10 (97036024737692) false).map Grid.toRows)
def box30498_13_gram2_left : Option (Grid 12) := box30498_13_gram2_leftRows.map Grid.ofRows
theorem box30498_13_gram2_left_eq : splitChild? row30498Orientation.signs box30498_13_gram2_run0 0 0 5 10 (97036024737692) false = box30498_13_gram2_left := by decide +kernel

def box30498_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram2_run0 0 0 5 10 (97036024737692) true).map Grid.toRows)
def box30498_13_gram2_right : Option (Grid 12) := box30498_13_gram2_rightRows.map Grid.ofRows
theorem box30498_13_gram2_right_eq : splitChild? row30498Orientation.signs box30498_13_gram2_run0 0 0 5 10 (97036024737692) true = box30498_13_gram2_right := by decide +kernel

theorem box30498_13_gram3_run : box30498_13_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram2_left

def box30498_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram2_left 0 0 2 10 (-71446237879839) false).map Grid.toRows)
def box30498_13_gram3_left : Option (Grid 12) := box30498_13_gram3_leftRows.map Grid.ofRows
theorem box30498_13_gram3_left_eq : splitChild? row30498Orientation.signs box30498_13_gram2_left 0 0 2 10 (-71446237879839) false = box30498_13_gram3_left := by decide +kernel

def box30498_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram2_left 0 0 2 10 (-71446237879839) true).map Grid.toRows)
def box30498_13_gram3_right : Option (Grid 12) := box30498_13_gram3_rightRows.map Grid.ofRows
theorem box30498_13_gram3_right_eq : splitChild? row30498Orientation.signs box30498_13_gram2_left 0 0 2 10 (-71446237879839) true = box30498_13_gram3_right := by decide +kernel

def box30498_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_13_gram4_run0 : Option (Grid 12) := box30498_13_gram4_run0Rows.map Grid.ofRows
theorem box30498_13_gram4_run0_eq : (box30498_13_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_13_gram4_run0 := by decide +kernel

theorem box30498_13_gram4_run : box30498_13_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_13_gram4_run0 :=
  box30498_13_gram4_run0_eq

def box30498_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_run0 0 0 5 10 (62359158420010) false).map Grid.toRows)
def box30498_13_gram4_left : Option (Grid 12) := box30498_13_gram4_leftRows.map Grid.ofRows
theorem box30498_13_gram4_left_eq : splitChild? row30498Orientation.signs box30498_13_gram4_run0 0 0 5 10 (62359158420010) false = box30498_13_gram4_left := by decide +kernel

def box30498_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_run0 0 0 5 10 (62359158420010) true).map Grid.toRows)
def box30498_13_gram4_right : Option (Grid 12) := box30498_13_gram4_rightRows.map Grid.ofRows
theorem box30498_13_gram4_right_eq : splitChild? row30498Orientation.signs box30498_13_gram4_run0 0 0 5 10 (62359158420010) true = box30498_13_gram4_right := by decide +kernel

theorem box30498_13_gram5_run : box30498_13_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram4_left

def box30498_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_left 0 0 2 10 (-93328210768595) false).map Grid.toRows)
def box30498_13_gram5_left : Option (Grid 12) := box30498_13_gram5_leftRows.map Grid.ofRows
theorem box30498_13_gram5_left_eq : splitChild? row30498Orientation.signs box30498_13_gram4_left 0 0 2 10 (-93328210768595) false = box30498_13_gram5_left := by decide +kernel

def box30498_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_left 0 0 2 10 (-93328210768595) true).map Grid.toRows)
def box30498_13_gram5_right : Option (Grid 12) := box30498_13_gram5_rightRows.map Grid.ofRows
theorem box30498_13_gram5_right_eq : splitChild? row30498Orientation.signs box30498_13_gram4_left 0 0 2 10 (-93328210768595) true = box30498_13_gram5_right := by decide +kernel

def box30498_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2))).map Grid.toRows)
def box30498_13_gram13_run0 : Option (Grid 12) := box30498_13_gram13_run0Rows.map Grid.ofRows
theorem box30498_13_gram13_run0_eq : (box30498_13_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2)) = box30498_13_gram13_run0 := by decide +kernel

theorem box30498_13_gram13_run : box30498_13_gram5_right.bind (run row30498Orientation.signs 2 0x65a776a2) = box30498_13_gram13_run0 :=
  box30498_13_gram13_run0_eq

def box30498_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram13_run0 0 0 5 10 (45020725261169) false).map Grid.toRows)
def box30498_13_gram13_left : Option (Grid 12) := box30498_13_gram13_leftRows.map Grid.ofRows
theorem box30498_13_gram13_left_eq : splitChild? row30498Orientation.signs box30498_13_gram13_run0 0 0 5 10 (45020725261169) false = box30498_13_gram13_left := by decide +kernel

def box30498_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram13_run0 0 0 5 10 (45020725261169) true).map Grid.toRows)
def box30498_13_gram13_right : Option (Grid 12) := box30498_13_gram13_rightRows.map Grid.ofRows
theorem box30498_13_gram13_right_eq : splitChild? row30498Orientation.signs box30498_13_gram13_run0 0 0 5 10 (45020725261169) true = box30498_13_gram13_right := by decide +kernel

theorem box30498_13_gram34_run : box30498_13_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram4_right

def box30498_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_right 0 0 2 10 (-93328210768595) false).map Grid.toRows)
def box30498_13_gram34_left : Option (Grid 12) := box30498_13_gram34_leftRows.map Grid.ofRows
theorem box30498_13_gram34_left_eq : splitChild? row30498Orientation.signs box30498_13_gram4_right 0 0 2 10 (-93328210768595) false = box30498_13_gram34_left := by decide +kernel

def box30498_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram4_right 0 0 2 10 (-93328210768595) true).map Grid.toRows)
def box30498_13_gram34_right : Option (Grid 12) := box30498_13_gram34_rightRows.map Grid.ofRows
theorem box30498_13_gram34_right_eq : splitChild? row30498Orientation.signs box30498_13_gram4_right 0 0 2 10 (-93328210768595) true = box30498_13_gram34_right := by decide +kernel

def box30498_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram34_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
def box30498_13_gram54_run0 : Option (Grid 12) := box30498_13_gram54_run0Rows.map Grid.ofRows
theorem box30498_13_gram54_run0_eq : (box30498_13_gram34_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_13_gram54_run0 := by decide +kernel

theorem box30498_13_gram54_run : box30498_13_gram34_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_13_gram54_run0 :=
  box30498_13_gram54_run0_eq

def box30498_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram54_run0 0 0 5 10 (79697591578851) false).map Grid.toRows)
def box30498_13_gram54_left : Option (Grid 12) := box30498_13_gram54_leftRows.map Grid.ofRows
theorem box30498_13_gram54_left_eq : splitChild? row30498Orientation.signs box30498_13_gram54_run0 0 0 5 10 (79697591578851) false = box30498_13_gram54_left := by decide +kernel

def box30498_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram54_run0 0 0 5 10 (79697591578851) true).map Grid.toRows)
def box30498_13_gram54_right : Option (Grid 12) := box30498_13_gram54_rightRows.map Grid.ofRows
theorem box30498_13_gram54_right_eq : splitChild? row30498Orientation.signs box30498_13_gram54_run0 0 0 5 10 (79697591578851) true = box30498_13_gram54_right := by decide +kernel

def box30498_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram54_left.bind (run row30498Orientation.signs 3 0x876265a775a2))).map Grid.toRows)
def box30498_13_gram55_run0 : Option (Grid 12) := box30498_13_gram55_run0Rows.map Grid.ofRows
theorem box30498_13_gram55_run0_eq : (box30498_13_gram54_left.bind (run row30498Orientation.signs 3 0x876265a775a2)) = box30498_13_gram55_run0 := by decide +kernel

theorem box30498_13_gram55_run : box30498_13_gram54_left.bind (run row30498Orientation.signs 3 0x876265a775a2) = box30498_13_gram55_run0 :=
  box30498_13_gram55_run0_eq

def box30498_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram55_run0 0 0 2 10 (-82387224324217) false).map Grid.toRows)
def box30498_13_gram55_left : Option (Grid 12) := box30498_13_gram55_leftRows.map Grid.ofRows
theorem box30498_13_gram55_left_eq : splitChild? row30498Orientation.signs box30498_13_gram55_run0 0 0 2 10 (-82387224324217) false = box30498_13_gram55_left := by decide +kernel

def box30498_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram55_run0 0 0 2 10 (-82387224324217) true).map Grid.toRows)
def box30498_13_gram55_right : Option (Grid 12) := box30498_13_gram55_rightRows.map Grid.ofRows
theorem box30498_13_gram55_right_eq : splitChild? row30498Orientation.signs box30498_13_gram55_run0 0 0 2 10 (-82387224324217) true = box30498_13_gram55_right := by decide +kernel

def box30498_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram54_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5))).map Grid.toRows)
def box30498_13_gram76_run0 : Option (Grid 12) := box30498_13_gram76_run0Rows.map Grid.ofRows
theorem box30498_13_gram76_run0_eq : (box30498_13_gram54_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5)) = box30498_13_gram76_run0 := by decide +kernel

theorem box30498_13_gram76_run : box30498_13_gram54_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5) = box30498_13_gram76_run0 :=
  box30498_13_gram76_run0_eq

def box30498_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram76_run0 0 0 2 10 (-82387224324217) false).map Grid.toRows)
def box30498_13_gram76_left : Option (Grid 12) := box30498_13_gram76_leftRows.map Grid.ofRows
theorem box30498_13_gram76_left_eq : splitChild? row30498Orientation.signs box30498_13_gram76_run0 0 0 2 10 (-82387224324217) false = box30498_13_gram76_left := by decide +kernel

def box30498_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram76_run0 0 0 2 10 (-82387224324217) true).map Grid.toRows)
def box30498_13_gram76_right : Option (Grid 12) := box30498_13_gram76_rightRows.map Grid.ofRows
theorem box30498_13_gram76_right_eq : splitChild? row30498Orientation.signs box30498_13_gram76_run0 0 0 2 10 (-82387224324217) true = box30498_13_gram76_right := by decide +kernel

def box30498_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram76_left.bind (run row30498Orientation.signs 3 0x65a775a2a072))).map Grid.toRows)
def box30498_13_gram77_run0 : Option (Grid 12) := box30498_13_gram77_run0Rows.map Grid.ofRows
theorem box30498_13_gram77_run0_eq : (box30498_13_gram76_left.bind (run row30498Orientation.signs 3 0x65a775a2a072)) = box30498_13_gram77_run0 := by decide +kernel

theorem box30498_13_gram77_run : box30498_13_gram76_left.bind (run row30498Orientation.signs 3 0x65a775a2a072) = box30498_13_gram77_run0 :=
  box30498_13_gram77_run0_eq

def box30498_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram77_run0 0 0 5 10 (88366808158271) false).map Grid.toRows)
def box30498_13_gram77_left : Option (Grid 12) := box30498_13_gram77_leftRows.map Grid.ofRows
theorem box30498_13_gram77_left_eq : splitChild? row30498Orientation.signs box30498_13_gram77_run0 0 0 5 10 (88366808158271) false = box30498_13_gram77_left := by decide +kernel

def box30498_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram77_run0 0 0 5 10 (88366808158271) true).map Grid.toRows)
def box30498_13_gram77_right : Option (Grid 12) := box30498_13_gram77_rightRows.map Grid.ofRows
theorem box30498_13_gram77_right_eq : splitChild? row30498Orientation.signs box30498_13_gram77_run0 0 0 5 10 (88366808158271) true = box30498_13_gram77_right := by decide +kernel

def box30498_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram76_right.bind (run row30498Orientation.signs 3 0x65a742a775a2))).map Grid.toRows)
def box30498_13_gram96_run0 : Option (Grid 12) := box30498_13_gram96_run0Rows.map Grid.ofRows
theorem box30498_13_gram96_run0_eq : (box30498_13_gram76_right.bind (run row30498Orientation.signs 3 0x65a742a775a2)) = box30498_13_gram96_run0 := by decide +kernel

theorem box30498_13_gram96_run : box30498_13_gram76_right.bind (run row30498Orientation.signs 3 0x65a742a775a2) = box30498_13_gram96_run0 :=
  box30498_13_gram96_run0_eq

def box30498_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram96_run0 0 0 5 10 (88366808158271) false).map Grid.toRows)
def box30498_13_gram96_left : Option (Grid 12) := box30498_13_gram96_leftRows.map Grid.ofRows
theorem box30498_13_gram96_left_eq : splitChild? row30498Orientation.signs box30498_13_gram96_run0 0 0 5 10 (88366808158271) false = box30498_13_gram96_left := by decide +kernel

def box30498_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram96_run0 0 0 5 10 (88366808158271) true).map Grid.toRows)
def box30498_13_gram96_right : Option (Grid 12) := box30498_13_gram96_rightRows.map Grid.ofRows
theorem box30498_13_gram96_right_eq : splitChild? row30498Orientation.signs box30498_13_gram96_run0 0 0 5 10 (88366808158271) true = box30498_13_gram96_right := by decide +kernel

def box30498_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
def box30498_13_gram124_run0 : Option (Grid 12) := box30498_13_gram124_run0Rows.map Grid.ofRows
theorem box30498_13_gram124_run0_eq : (box30498_13_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_13_gram124_run0 := by decide +kernel

theorem box30498_13_gram124_run : box30498_13_gram2_right.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_13_gram124_run0 :=
  box30498_13_gram124_run0_eq

def box30498_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram124_run0 0 0 2 10 (-71446237879839) false).map Grid.toRows)
def box30498_13_gram124_left : Option (Grid 12) := box30498_13_gram124_leftRows.map Grid.ofRows
theorem box30498_13_gram124_left_eq : splitChild? row30498Orientation.signs box30498_13_gram124_run0 0 0 2 10 (-71446237879839) false = box30498_13_gram124_left := by decide +kernel

def box30498_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram124_run0 0 0 2 10 (-71446237879839) true).map Grid.toRows)
def box30498_13_gram124_right : Option (Grid 12) := box30498_13_gram124_rightRows.map Grid.ofRows
theorem box30498_13_gram124_right_eq : splitChild? row30498Orientation.signs box30498_13_gram124_run0 0 0 2 10 (-71446237879839) true = box30498_13_gram124_right := by decide +kernel

def box30498_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram124_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_13_gram125_run0 : Option (Grid 12) := box30498_13_gram125_run0Rows.map Grid.ofRows
theorem box30498_13_gram125_run0_eq : (box30498_13_gram124_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_13_gram125_run0 := by decide +kernel

theorem box30498_13_gram125_run : box30498_13_gram124_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_13_gram125_run0 :=
  box30498_13_gram125_run0_eq

def box30498_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram125_run0 0 0 5 10 (127138079282811) false).map Grid.toRows)
def box30498_13_gram125_left : Option (Grid 12) := box30498_13_gram125_leftRows.map Grid.ofRows
theorem box30498_13_gram125_left_eq : splitChild? row30498Orientation.signs box30498_13_gram125_run0 0 0 5 10 (127138079282811) false = box30498_13_gram125_left := by decide +kernel

def box30498_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram125_run0 0 0 5 10 (127138079282811) true).map Grid.toRows)
def box30498_13_gram125_right : Option (Grid 12) := box30498_13_gram125_rightRows.map Grid.ofRows
theorem box30498_13_gram125_right_eq : splitChild? row30498Orientation.signs box30498_13_gram125_run0 0 0 5 10 (127138079282811) true = box30498_13_gram125_right := by decide +kernel

theorem box30498_13_gram126_run : box30498_13_gram125_left.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram125_left :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram125_left

def box30498_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram125_left 0 0 2 10 (-93328210768595) false).map Grid.toRows)
def box30498_13_gram126_left : Option (Grid 12) := box30498_13_gram126_leftRows.map Grid.ofRows
theorem box30498_13_gram126_left_eq : splitChild? row30498Orientation.signs box30498_13_gram125_left 0 0 2 10 (-93328210768595) false = box30498_13_gram126_left := by decide +kernel

def box30498_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram125_left 0 0 2 10 (-93328210768595) true).map Grid.toRows)
def box30498_13_gram126_right : Option (Grid 12) := box30498_13_gram126_rightRows.map Grid.ofRows
theorem box30498_13_gram126_right_eq : splitChild? row30498Orientation.signs box30498_13_gram125_left 0 0 2 10 (-93328210768595) true = box30498_13_gram126_right := by decide +kernel

def box30498_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram126_right.bind (run row30498Orientation.signs 1 0x92a7))).map Grid.toRows)
def box30498_13_gram128_run0 : Option (Grid 12) := box30498_13_gram128_run0Rows.map Grid.ofRows
theorem box30498_13_gram128_run0_eq : (box30498_13_gram126_right.bind (run row30498Orientation.signs 1 0x92a7)) = box30498_13_gram128_run0 := by decide +kernel

theorem box30498_13_gram128_run : box30498_13_gram126_right.bind (run row30498Orientation.signs 1 0x92a7) = box30498_13_gram128_run0 :=
  box30498_13_gram128_run0_eq

def box30498_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram128_run0 0 0 5 10 (112087052010251) false).map Grid.toRows)
def box30498_13_gram128_left : Option (Grid 12) := box30498_13_gram128_leftRows.map Grid.ofRows
theorem box30498_13_gram128_left_eq : splitChild? row30498Orientation.signs box30498_13_gram128_run0 0 0 5 10 (112087052010251) false = box30498_13_gram128_left := by decide +kernel

def box30498_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram128_run0 0 0 5 10 (112087052010251) true).map Grid.toRows)
def box30498_13_gram128_right : Option (Grid 12) := box30498_13_gram128_rightRows.map Grid.ofRows
theorem box30498_13_gram128_right_eq : splitChild? row30498Orientation.signs box30498_13_gram128_run0 0 0 5 10 (112087052010251) true = box30498_13_gram128_right := by decide +kernel

theorem box30498_13_gram129_run : box30498_13_gram128_left.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram128_left :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram128_left

def box30498_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram128_left 0 0 2 10 (-82387224324217) false).map Grid.toRows)
def box30498_13_gram129_left : Option (Grid 12) := box30498_13_gram129_leftRows.map Grid.ofRows
theorem box30498_13_gram129_left_eq : splitChild? row30498Orientation.signs box30498_13_gram128_left 0 0 2 10 (-82387224324217) false = box30498_13_gram129_left := by decide +kernel

def box30498_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram128_left 0 0 2 10 (-82387224324217) true).map Grid.toRows)
def box30498_13_gram129_right : Option (Grid 12) := box30498_13_gram129_rightRows.map Grid.ofRows
theorem box30498_13_gram129_right_eq : splitChild? row30498Orientation.signs box30498_13_gram128_left 0 0 2 10 (-82387224324217) true = box30498_13_gram129_right := by decide +kernel

def box30498_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram129_right.bind (run row30498Orientation.signs 2 0x876276a2))).map Grid.toRows)
def box30498_13_gram139_run0 : Option (Grid 12) := box30498_13_gram139_run0Rows.map Grid.ofRows
theorem box30498_13_gram139_run0_eq : (box30498_13_gram129_right.bind (run row30498Orientation.signs 2 0x876276a2)) = box30498_13_gram139_run0 := by decide +kernel

theorem box30498_13_gram139_run : box30498_13_gram129_right.bind (run row30498Orientation.signs 2 0x876276a2) = box30498_13_gram139_run0 :=
  box30498_13_gram139_run0_eq

def box30498_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram139_run0 0 0 5 10 (104561538373971) false).map Grid.toRows)
def box30498_13_gram139_left : Option (Grid 12) := box30498_13_gram139_leftRows.map Grid.ofRows
theorem box30498_13_gram139_left_eq : splitChild? row30498Orientation.signs box30498_13_gram139_run0 0 0 5 10 (104561538373971) false = box30498_13_gram139_left := by decide +kernel

def box30498_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram139_run0 0 0 5 10 (104561538373971) true).map Grid.toRows)
def box30498_13_gram139_right : Option (Grid 12) := box30498_13_gram139_rightRows.map Grid.ofRows
theorem box30498_13_gram139_right_eq : splitChild? row30498Orientation.signs box30498_13_gram139_run0 0 0 5 10 (104561538373971) true = box30498_13_gram139_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
