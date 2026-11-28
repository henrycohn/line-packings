module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
def box36647_11_start : Option (Grid 11) := box36647_11_startRows.map Grid.ofRows
theorem box36647_11_start_eq : (some (angleStart row36647Pattern row36647Cuts (198946249656300, 199376114722296))) = box36647_11_start := by decide +kernel

def box36647_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_start.bind (run row36647Orientation.signs 2 0x92763270))).map Grid.toRows)
def box36647_11_gram0_run0 : Option (Grid 11) := box36647_11_gram0_run0Rows.map Grid.ofRows
theorem box36647_11_gram0_run0_eq : (box36647_11_start.bind (run row36647Orientation.signs 2 0x92763270)) = box36647_11_gram0_run0 := by decide +kernel

theorem box36647_11_gram0_run : box36647_11_start.bind (run row36647Orientation.signs 2 0x92763270) = box36647_11_gram0_run0 :=
  box36647_11_gram0_run0_eq

def box36647_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram0_run0 0 0 4 5 (99565591750783) false).map Grid.toRows)
def box36647_11_gram0_left : Option (Grid 11) := box36647_11_gram0_leftRows.map Grid.ofRows
theorem box36647_11_gram0_left_eq : splitChild? row36647Orientation.signs box36647_11_gram0_run0 0 0 4 5 (99565591750783) false = box36647_11_gram0_left := by decide +kernel

def box36647_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram0_run0 0 0 4 5 (99565591750783) true).map Grid.toRows)
def box36647_11_gram0_right : Option (Grid 11) := box36647_11_gram0_rightRows.map Grid.ofRows
theorem box36647_11_gram0_right_eq : splitChild? row36647Orientation.signs box36647_11_gram0_run0 0 0 4 5 (99565591750783) true = box36647_11_gram0_right := by decide +kernel

theorem box36647_11_gram1_run : box36647_11_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram0_left

def box36647_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram0_left 0 0 4 6 (-99565591750783) false).map Grid.toRows)
def box36647_11_gram1_left : Option (Grid 11) := box36647_11_gram1_leftRows.map Grid.ofRows
theorem box36647_11_gram1_left_eq : splitChild? row36647Orientation.signs box36647_11_gram0_left 0 0 4 6 (-99565591750783) false = box36647_11_gram1_left := by decide +kernel

def box36647_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram0_left 0 0 4 6 (-99565591750783) true).map Grid.toRows)
def box36647_11_gram1_right : Option (Grid 11) := box36647_11_gram1_rightRows.map Grid.ofRows
theorem box36647_11_gram1_right_eq : splitChild? row36647Orientation.signs box36647_11_gram0_left 0 0 4 6 (-99565591750783) true = box36647_11_gram1_right := by decide +kernel

theorem box36647_11_gram2_run : box36647_11_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram1_left

def box36647_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram1_left 0 0 5 6 (99565591750783) false).map Grid.toRows)
def box36647_11_gram2_left : Option (Grid 11) := box36647_11_gram2_leftRows.map Grid.ofRows
theorem box36647_11_gram2_left_eq : splitChild? row36647Orientation.signs box36647_11_gram1_left 0 0 5 6 (99565591750783) false = box36647_11_gram2_left := by decide +kernel

def box36647_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram1_left 0 0 5 6 (99565591750783) true).map Grid.toRows)
def box36647_11_gram2_right : Option (Grid 11) := box36647_11_gram2_rightRows.map Grid.ofRows
theorem box36647_11_gram2_right_eq : splitChild? row36647Orientation.signs box36647_11_gram1_left 0 0 5 6 (99565591750783) true = box36647_11_gram2_right := by decide +kernel

def box36647_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_11_gram3_run0 : Option (Grid 11) := box36647_11_gram3_run0Rows.map Grid.ofRows
theorem box36647_11_gram3_run0_eq : (box36647_11_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_11_gram3_run0 := by decide +kernel

theorem box36647_11_gram3_run : box36647_11_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_11_gram3_run0 :=
  box36647_11_gram3_run0_eq

def box36647_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram3_run0 0 0 4 5 (49660330265026) false).map Grid.toRows)
def box36647_11_gram3_left : Option (Grid 11) := box36647_11_gram3_leftRows.map Grid.ofRows
theorem box36647_11_gram3_left_eq : splitChild? row36647Orientation.signs box36647_11_gram3_run0 0 0 4 5 (49660330265026) false = box36647_11_gram3_left := by decide +kernel

def box36647_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram3_run0 0 0 4 5 (49660330265026) true).map Grid.toRows)
def box36647_11_gram3_right : Option (Grid 11) := box36647_11_gram3_rightRows.map Grid.ofRows
theorem box36647_11_gram3_right_eq : splitChild? row36647Orientation.signs box36647_11_gram3_run0 0 0 4 5 (49660330265026) true = box36647_11_gram3_right := by decide +kernel

def box36647_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_11_gram4_run0 : Option (Grid 11) := box36647_11_gram4_run0Rows.map Grid.ofRows
theorem box36647_11_gram4_run0_eq : (box36647_11_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_11_gram4_run0 := by decide +kernel

theorem box36647_11_gram4_run : box36647_11_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_11_gram4_run0 :=
  box36647_11_gram4_run0_eq

def box36647_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram4_run0 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram4_left : Option (Grid 11) := box36647_11_gram4_leftRows.map Grid.ofRows
theorem box36647_11_gram4_left_eq : splitChild? row36647Orientation.signs box36647_11_gram4_run0 0 0 4 6 (-149470853236540) false = box36647_11_gram4_left := by decide +kernel

def box36647_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram4_run0 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram4_right : Option (Grid 11) := box36647_11_gram4_rightRows.map Grid.ofRows
theorem box36647_11_gram4_right_eq : splitChild? row36647Orientation.signs box36647_11_gram4_run0 0 0 4 6 (-149470853236540) true = box36647_11_gram4_right := by decide +kernel

def box36647_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram4_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_11_gram5_run0 : Option (Grid 11) := box36647_11_gram5_run0Rows.map Grid.ofRows
theorem box36647_11_gram5_run0_eq : (box36647_11_gram4_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_11_gram5_run0 := by decide +kernel

theorem box36647_11_gram5_run : box36647_11_gram4_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_11_gram5_run0 :=
  box36647_11_gram5_run0_eq

def box36647_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram5_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
def box36647_11_gram5_left : Option (Grid 11) := box36647_11_gram5_leftRows.map Grid.ofRows
theorem box36647_11_gram5_left_eq : splitChild? row36647Orientation.signs box36647_11_gram5_run0 0 0 5 6 (49660330265026) false = box36647_11_gram5_left := by decide +kernel

def box36647_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram5_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
def box36647_11_gram5_right : Option (Grid 11) := box36647_11_gram5_rightRows.map Grid.ofRows
theorem box36647_11_gram5_right_eq : splitChild? row36647Orientation.signs box36647_11_gram5_run0 0 0 5 6 (49660330265026) true = box36647_11_gram5_right := by decide +kernel

theorem box36647_11_gram19_run : box36647_11_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram5_right

def box36647_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram5_right 0 0 5 6 (74612961007904) false).map Grid.toRows)
def box36647_11_gram19_left : Option (Grid 11) := box36647_11_gram19_leftRows.map Grid.ofRows
theorem box36647_11_gram19_left_eq : splitChild? row36647Orientation.signs box36647_11_gram5_right 0 0 5 6 (74612961007904) false = box36647_11_gram19_left := by decide +kernel

def box36647_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram5_right 0 0 5 6 (74612961007904) true).map Grid.toRows)
def box36647_11_gram19_right : Option (Grid 11) := box36647_11_gram19_rightRows.map Grid.ofRows
theorem box36647_11_gram19_right_eq : splitChild? row36647Orientation.signs box36647_11_gram5_right 0 0 5 6 (74612961007904) true = box36647_11_gram19_right := by decide +kernel

def box36647_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram19_left.bind (run row36647Orientation.signs 7 0x21a6615221a661949154a2659564))).map Grid.toRows)
def box36647_11_gram20_run0 : Option (Grid 11) := box36647_11_gram20_run0Rows.map Grid.ofRows
theorem box36647_11_gram20_run0_eq : (box36647_11_gram19_left.bind (run row36647Orientation.signs 7 0x21a6615221a661949154a2659564)) = box36647_11_gram20_run0 := by decide +kernel

theorem box36647_11_gram20_run : box36647_11_gram19_left.bind (run row36647Orientation.signs 7 0x21a6615221a661949154a2659564) = box36647_11_gram20_run0 :=
  box36647_11_gram20_run0_eq

def box36647_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram20_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
def box36647_11_gram20_left : Option (Grid 11) := box36647_11_gram20_leftRows.map Grid.ofRows
theorem box36647_11_gram20_left_eq : splitChild? row36647Orientation.signs box36647_11_gram20_run0 0 0 4 5 (24707699522148) false = box36647_11_gram20_left := by decide +kernel

def box36647_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram20_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
def box36647_11_gram20_right : Option (Grid 11) := box36647_11_gram20_rightRows.map Grid.ofRows
theorem box36647_11_gram20_right_eq : splitChild? row36647Orientation.signs box36647_11_gram20_run0 0 0 4 5 (24707699522148) true = box36647_11_gram20_right := by decide +kernel

def box36647_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram19_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
def box36647_11_gram55_run0 : Option (Grid 11) := box36647_11_gram55_run0Rows.map Grid.ofRows
theorem box36647_11_gram55_run0_eq : (box36647_11_gram19_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_11_gram55_run0 := by decide +kernel

theorem box36647_11_gram55_run : box36647_11_gram19_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_11_gram55_run0 :=
  box36647_11_gram55_run0_eq

def box36647_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram55_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
def box36647_11_gram55_left : Option (Grid 11) := box36647_11_gram55_leftRows.map Grid.ofRows
theorem box36647_11_gram55_left_eq : splitChild? row36647Orientation.signs box36647_11_gram55_run0 0 0 4 5 (24707699522148) false = box36647_11_gram55_left := by decide +kernel

def box36647_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram55_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
def box36647_11_gram55_right : Option (Grid 11) := box36647_11_gram55_rightRows.map Grid.ofRows
theorem box36647_11_gram55_right_eq : splitChild? row36647Orientation.signs box36647_11_gram55_run0 0 0 4 5 (24707699522148) true = box36647_11_gram55_right := by decide +kernel

theorem box36647_11_gram119_run : box36647_11_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram3_right

def box36647_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram3_right 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram119_left : Option (Grid 11) := box36647_11_gram119_leftRows.map Grid.ofRows
theorem box36647_11_gram119_left_eq : splitChild? row36647Orientation.signs box36647_11_gram3_right 0 0 4 6 (-149470853236540) false = box36647_11_gram119_left := by decide +kernel

def box36647_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram3_right 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram119_right : Option (Grid 11) := box36647_11_gram119_rightRows.map Grid.ofRows
theorem box36647_11_gram119_right_eq : splitChild? row36647Orientation.signs box36647_11_gram3_right 0 0 4 6 (-149470853236540) true = box36647_11_gram119_right := by decide +kernel

def box36647_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram119_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_11_gram120_run0 : Option (Grid 11) := box36647_11_gram120_run0Rows.map Grid.ofRows
theorem box36647_11_gram120_run0_eq : (box36647_11_gram119_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_11_gram120_run0 := by decide +kernel

theorem box36647_11_gram120_run : box36647_11_gram119_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_11_gram120_run0 :=
  box36647_11_gram120_run0_eq

def box36647_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram120_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
def box36647_11_gram120_left : Option (Grid 11) := box36647_11_gram120_leftRows.map Grid.ofRows
theorem box36647_11_gram120_left_eq : splitChild? row36647Orientation.signs box36647_11_gram120_run0 0 0 5 6 (49660330265026) false = box36647_11_gram120_left := by decide +kernel

def box36647_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram120_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
def box36647_11_gram120_right : Option (Grid 11) := box36647_11_gram120_rightRows.map Grid.ofRows
theorem box36647_11_gram120_right_eq : splitChild? row36647Orientation.signs box36647_11_gram120_run0 0 0 5 6 (49660330265026) true = box36647_11_gram120_right := by decide +kernel

theorem box36647_11_gram136_run : box36647_11_gram120_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram120_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram120_right

def box36647_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram120_right 0 0 4 5 (74612961007904) false).map Grid.toRows)
def box36647_11_gram136_left : Option (Grid 11) := box36647_11_gram136_leftRows.map Grid.ofRows
theorem box36647_11_gram136_left_eq : splitChild? row36647Orientation.signs box36647_11_gram120_right 0 0 4 5 (74612961007904) false = box36647_11_gram136_left := by decide +kernel

def box36647_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram120_right 0 0 4 5 (74612961007904) true).map Grid.toRows)
def box36647_11_gram136_right : Option (Grid 11) := box36647_11_gram136_rightRows.map Grid.ofRows
theorem box36647_11_gram136_right_eq : splitChild? row36647Orientation.signs box36647_11_gram120_right 0 0 4 5 (74612961007904) true = box36647_11_gram136_right := by decide +kernel

theorem box36647_11_gram137_run : box36647_11_gram136_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram136_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram136_left

def box36647_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram136_left 0 0 5 6 (74612961007904) false).map Grid.toRows)
def box36647_11_gram137_left : Option (Grid 11) := box36647_11_gram137_leftRows.map Grid.ofRows
theorem box36647_11_gram137_left_eq : splitChild? row36647Orientation.signs box36647_11_gram136_left 0 0 5 6 (74612961007904) false = box36647_11_gram137_left := by decide +kernel

def box36647_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram136_left 0 0 5 6 (74612961007904) true).map Grid.toRows)
def box36647_11_gram137_right : Option (Grid 11) := box36647_11_gram137_rightRows.map Grid.ofRows
theorem box36647_11_gram137_right_eq : splitChild? row36647Orientation.signs box36647_11_gram136_left 0 0 5 6 (74612961007904) true = box36647_11_gram137_right := by decide +kernel

theorem box36647_11_gram176_run : box36647_11_gram136_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram136_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram136_right

def box36647_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram136_right 0 0 5 6 (74612961007904) false).map Grid.toRows)
def box36647_11_gram176_left : Option (Grid 11) := box36647_11_gram176_leftRows.map Grid.ofRows
theorem box36647_11_gram176_left_eq : splitChild? row36647Orientation.signs box36647_11_gram136_right 0 0 5 6 (74612961007904) false = box36647_11_gram176_left := by decide +kernel

def box36647_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram136_right 0 0 5 6 (74612961007904) true).map Grid.toRows)
def box36647_11_gram176_right : Option (Grid 11) := box36647_11_gram176_rightRows.map Grid.ofRows
theorem box36647_11_gram176_right_eq : splitChild? row36647Orientation.signs box36647_11_gram136_right 0 0 5 6 (74612961007904) true = box36647_11_gram176_right := by decide +kernel

def box36647_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_11_gram224_run0 : Option (Grid 11) := box36647_11_gram224_run0Rows.map Grid.ofRows
theorem box36647_11_gram224_run0_eq : (box36647_11_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_11_gram224_run0 := by decide +kernel

theorem box36647_11_gram224_run : box36647_11_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_11_gram224_run0 :=
  box36647_11_gram224_run0_eq

def box36647_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_run0 0 0 4 5 (49660330265026) false).map Grid.toRows)
def box36647_11_gram224_left : Option (Grid 11) := box36647_11_gram224_leftRows.map Grid.ofRows
theorem box36647_11_gram224_left_eq : splitChild? row36647Orientation.signs box36647_11_gram224_run0 0 0 4 5 (49660330265026) false = box36647_11_gram224_left := by decide +kernel

def box36647_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_run0 0 0 4 5 (49660330265026) true).map Grid.toRows)
def box36647_11_gram224_right : Option (Grid 11) := box36647_11_gram224_rightRows.map Grid.ofRows
theorem box36647_11_gram224_right_eq : splitChild? row36647Orientation.signs box36647_11_gram224_run0 0 0 4 5 (49660330265026) true = box36647_11_gram224_right := by decide +kernel

theorem box36647_11_gram225_run : box36647_11_gram224_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram224_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram224_left

def box36647_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_left 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram225_left : Option (Grid 11) := box36647_11_gram225_leftRows.map Grid.ofRows
theorem box36647_11_gram225_left_eq : splitChild? row36647Orientation.signs box36647_11_gram224_left 0 0 4 6 (-149470853236540) false = box36647_11_gram225_left := by decide +kernel

def box36647_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_left 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram225_right : Option (Grid 11) := box36647_11_gram225_rightRows.map Grid.ofRows
theorem box36647_11_gram225_right_eq : splitChild? row36647Orientation.signs box36647_11_gram224_left 0 0 4 6 (-149470853236540) true = box36647_11_gram225_right := by decide +kernel

def box36647_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram225_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_11_gram226_run0 : Option (Grid 11) := box36647_11_gram226_run0Rows.map Grid.ofRows
theorem box36647_11_gram226_run0_eq : (box36647_11_gram225_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_11_gram226_run0 := by decide +kernel

theorem box36647_11_gram226_run : box36647_11_gram225_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_11_gram226_run0 :=
  box36647_11_gram226_run0_eq

def box36647_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram226_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
def box36647_11_gram226_left : Option (Grid 11) := box36647_11_gram226_leftRows.map Grid.ofRows
theorem box36647_11_gram226_left_eq : splitChild? row36647Orientation.signs box36647_11_gram226_run0 0 0 5 6 (149470853236539) false = box36647_11_gram226_left := by decide +kernel

def box36647_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram226_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
def box36647_11_gram226_right : Option (Grid 11) := box36647_11_gram226_rightRows.map Grid.ofRows
theorem box36647_11_gram226_right_eq : splitChild? row36647Orientation.signs box36647_11_gram226_run0 0 0 5 6 (149470853236539) true = box36647_11_gram226_right := by decide +kernel

def box36647_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram226_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_11_gram227_run0 : Option (Grid 11) := box36647_11_gram227_run0Rows.map Grid.ofRows
theorem box36647_11_gram227_run0_eq : (box36647_11_gram226_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram227_run0 := by decide +kernel

theorem box36647_11_gram227_run : box36647_11_gram226_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram227_run0 :=
  box36647_11_gram227_run0_eq

def box36647_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram227_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
def box36647_11_gram227_left : Option (Grid 11) := box36647_11_gram227_leftRows.map Grid.ofRows
theorem box36647_11_gram227_left_eq : splitChild? row36647Orientation.signs box36647_11_gram227_run0 0 0 4 5 (24707699522148) false = box36647_11_gram227_left := by decide +kernel

def box36647_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram227_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
def box36647_11_gram227_right : Option (Grid 11) := box36647_11_gram227_rightRows.map Grid.ofRows
theorem box36647_11_gram227_right_eq : splitChild? row36647Orientation.signs box36647_11_gram227_run0 0 0 4 5 (24707699522148) true = box36647_11_gram227_right := by decide +kernel

def box36647_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram227_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_11_gram228_run0 : Option (Grid 11) := box36647_11_gram228_run0Rows.map Grid.ofRows
theorem box36647_11_gram228_run0_eq : (box36647_11_gram227_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_11_gram228_run0 := by decide +kernel

theorem box36647_11_gram228_run : box36647_11_gram227_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_11_gram228_run0 :=
  box36647_11_gram228_run0_eq

def box36647_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram228_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
def box36647_11_gram228_left : Option (Grid 11) := box36647_11_gram228_leftRows.map Grid.ofRows
theorem box36647_11_gram228_left_eq : splitChild? row36647Orientation.signs box36647_11_gram228_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram228_left := by decide +kernel

def box36647_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram228_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
def box36647_11_gram228_right : Option (Grid 11) := box36647_11_gram228_rightRows.map Grid.ofRows
theorem box36647_11_gram228_right_eq : splitChild? row36647Orientation.signs box36647_11_gram228_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram228_right := by decide +kernel

theorem box36647_11_gram273_run : box36647_11_gram227_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram227_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram227_right

def box36647_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram227_right 0 0 4 6 (-174423483979418) false).map Grid.toRows)
def box36647_11_gram273_left : Option (Grid 11) := box36647_11_gram273_leftRows.map Grid.ofRows
theorem box36647_11_gram273_left_eq : splitChild? row36647Orientation.signs box36647_11_gram227_right 0 0 4 6 (-174423483979418) false = box36647_11_gram273_left := by decide +kernel

def box36647_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram227_right 0 0 4 6 (-174423483979418) true).map Grid.toRows)
def box36647_11_gram273_right : Option (Grid 11) := box36647_11_gram273_rightRows.map Grid.ofRows
theorem box36647_11_gram273_right_eq : splitChild? row36647Orientation.signs box36647_11_gram227_right 0 0 4 6 (-174423483979418) true = box36647_11_gram273_right := by decide +kernel

def box36647_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram273_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_11_gram274_run0 : Option (Grid 11) := box36647_11_gram274_run0Rows.map Grid.ofRows
theorem box36647_11_gram274_run0_eq : (box36647_11_gram273_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_11_gram274_run0 := by decide +kernel

theorem box36647_11_gram274_run : box36647_11_gram273_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_11_gram274_run0 :=
  box36647_11_gram274_run0_eq

def box36647_11_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram274_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
def box36647_11_gram274_left : Option (Grid 11) := box36647_11_gram274_leftRows.map Grid.ofRows
theorem box36647_11_gram274_left_eq : splitChild? row36647Orientation.signs box36647_11_gram274_run0 0 0 5 6 (124518222493661) false = box36647_11_gram274_left := by decide +kernel

def box36647_11_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram274_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
def box36647_11_gram274_right : Option (Grid 11) := box36647_11_gram274_rightRows.map Grid.ofRows
theorem box36647_11_gram274_right_eq : splitChild? row36647Orientation.signs box36647_11_gram274_run0 0 0 5 6 (124518222493661) true = box36647_11_gram274_right := by decide +kernel

def box36647_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram226_right.bind (run row36647Orientation.signs 3 0x927650627652))).map Grid.toRows)
def box36647_11_gram322_run0 : Option (Grid 11) := box36647_11_gram322_run0Rows.map Grid.ofRows
theorem box36647_11_gram322_run0_eq : (box36647_11_gram226_right.bind (run row36647Orientation.signs 3 0x927650627652)) = box36647_11_gram322_run0 := by decide +kernel

theorem box36647_11_gram322_run : box36647_11_gram226_right.bind (run row36647Orientation.signs 3 0x927650627652) = box36647_11_gram322_run0 :=
  box36647_11_gram322_run0_eq

def box36647_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram322_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
def box36647_11_gram322_left : Option (Grid 11) := box36647_11_gram322_leftRows.map Grid.ofRows
theorem box36647_11_gram322_left_eq : splitChild? row36647Orientation.signs box36647_11_gram322_run0 0 0 5 6 (174423483979417) false = box36647_11_gram322_left := by decide +kernel

def box36647_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram322_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
def box36647_11_gram322_right : Option (Grid 11) := box36647_11_gram322_rightRows.map Grid.ofRows
theorem box36647_11_gram322_right_eq : splitChild? row36647Orientation.signs box36647_11_gram322_run0 0 0 5 6 (174423483979417) true = box36647_11_gram322_right := by decide +kernel

def box36647_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram322_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
def box36647_11_gram323_run0 : Option (Grid 11) := box36647_11_gram323_run0Rows.map Grid.ofRows
theorem box36647_11_gram323_run0_eq : (box36647_11_gram322_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_11_gram323_run0 := by decide +kernel

theorem box36647_11_gram323_run : box36647_11_gram322_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_11_gram323_run0 :=
  box36647_11_gram323_run0_eq

def box36647_11_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram323_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
def box36647_11_gram323_left : Option (Grid 11) := box36647_11_gram323_leftRows.map Grid.ofRows
theorem box36647_11_gram323_left_eq : splitChild? row36647Orientation.signs box36647_11_gram323_run0 0 0 4 5 (24707699522148) false = box36647_11_gram323_left := by decide +kernel

def box36647_11_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram323_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
def box36647_11_gram323_right : Option (Grid 11) := box36647_11_gram323_rightRows.map Grid.ofRows
theorem box36647_11_gram323_right_eq : splitChild? row36647Orientation.signs box36647_11_gram323_run0 0 0 4 5 (24707699522148) true = box36647_11_gram323_right := by decide +kernel

def box36647_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram323_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_11_gram324_run0 : Option (Grid 11) := box36647_11_gram324_run0Rows.map Grid.ofRows
theorem box36647_11_gram324_run0_eq : (box36647_11_gram323_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_11_gram324_run0 := by decide +kernel

theorem box36647_11_gram324_run : box36647_11_gram323_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_11_gram324_run0 :=
  box36647_11_gram324_run0_eq

def box36647_11_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram324_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
def box36647_11_gram324_left : Option (Grid 11) := box36647_11_gram324_leftRows.map Grid.ofRows
theorem box36647_11_gram324_left_eq : splitChild? row36647Orientation.signs box36647_11_gram324_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram324_left := by decide +kernel

def box36647_11_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram324_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
def box36647_11_gram324_right : Option (Grid 11) := box36647_11_gram324_rightRows.map Grid.ofRows
theorem box36647_11_gram324_right_eq : splitChild? row36647Orientation.signs box36647_11_gram324_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram324_right := by decide +kernel

def box36647_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram322_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265))).map Grid.toRows)
def box36647_11_gram386_run0 : Option (Grid 11) := box36647_11_gram386_run0Rows.map Grid.ofRows
theorem box36647_11_gram386_run0_eq : (box36647_11_gram322_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265)) = box36647_11_gram386_run0 := by decide +kernel

theorem box36647_11_gram386_run : box36647_11_gram322_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265) = box36647_11_gram386_run0 :=
  box36647_11_gram386_run0_eq

def box36647_11_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram386_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
def box36647_11_gram386_left : Option (Grid 11) := box36647_11_gram386_leftRows.map Grid.ofRows
theorem box36647_11_gram386_left_eq : splitChild? row36647Orientation.signs box36647_11_gram386_run0 0 0 4 5 (24707699522148) false = box36647_11_gram386_left := by decide +kernel

def box36647_11_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram386_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
def box36647_11_gram386_right : Option (Grid 11) := box36647_11_gram386_rightRows.map Grid.ofRows
theorem box36647_11_gram386_right_eq : splitChild? row36647Orientation.signs box36647_11_gram386_run0 0 0 4 5 (24707699522148) true = box36647_11_gram386_right := by decide +kernel

theorem box36647_11_gram468_run : box36647_11_gram224_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram224_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram224_right

def box36647_11_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_right 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram468_left : Option (Grid 11) := box36647_11_gram468_leftRows.map Grid.ofRows
theorem box36647_11_gram468_left_eq : splitChild? row36647Orientation.signs box36647_11_gram224_right 0 0 4 6 (-149470853236540) false = box36647_11_gram468_left := by decide +kernel

def box36647_11_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram224_right 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram468_right : Option (Grid 11) := box36647_11_gram468_rightRows.map Grid.ofRows
theorem box36647_11_gram468_right_eq : splitChild? row36647Orientation.signs box36647_11_gram224_right 0 0 4 6 (-149470853236540) true = box36647_11_gram468_right := by decide +kernel

def box36647_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram468_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_11_gram469_run0 : Option (Grid 11) := box36647_11_gram469_run0Rows.map Grid.ofRows
theorem box36647_11_gram469_run0_eq : (box36647_11_gram468_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram469_run0 := by decide +kernel

theorem box36647_11_gram469_run : box36647_11_gram468_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram469_run0 :=
  box36647_11_gram469_run0_eq

def box36647_11_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram469_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
def box36647_11_gram469_left : Option (Grid 11) := box36647_11_gram469_leftRows.map Grid.ofRows
theorem box36647_11_gram469_left_eq : splitChild? row36647Orientation.signs box36647_11_gram469_run0 0 0 5 6 (149470853236539) false = box36647_11_gram469_left := by decide +kernel

def box36647_11_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram469_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
def box36647_11_gram469_right : Option (Grid 11) := box36647_11_gram469_rightRows.map Grid.ofRows
theorem box36647_11_gram469_right_eq : splitChild? row36647Orientation.signs box36647_11_gram469_run0 0 0 5 6 (149470853236539) true = box36647_11_gram469_right := by decide +kernel

theorem box36647_11_gram470_run : box36647_11_gram469_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram469_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram469_left

def box36647_11_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram469_left 0 0 4 5 (74612961007904) false).map Grid.toRows)
def box36647_11_gram470_left : Option (Grid 11) := box36647_11_gram470_leftRows.map Grid.ofRows
theorem box36647_11_gram470_left_eq : splitChild? row36647Orientation.signs box36647_11_gram469_left 0 0 4 5 (74612961007904) false = box36647_11_gram470_left := by decide +kernel

def box36647_11_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram469_left 0 0 4 5 (74612961007904) true).map Grid.toRows)
def box36647_11_gram470_right : Option (Grid 11) := box36647_11_gram470_rightRows.map Grid.ofRows
theorem box36647_11_gram470_right_eq : splitChild? row36647Orientation.signs box36647_11_gram469_left 0 0 4 5 (74612961007904) true = box36647_11_gram470_right := by decide +kernel

theorem box36647_11_gram471_run : box36647_11_gram470_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram470_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram470_left

def box36647_11_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram470_left 0 0 4 6 (-174423483979418) false).map Grid.toRows)
def box36647_11_gram471_left : Option (Grid 11) := box36647_11_gram471_leftRows.map Grid.ofRows
theorem box36647_11_gram471_left_eq : splitChild? row36647Orientation.signs box36647_11_gram470_left 0 0 4 6 (-174423483979418) false = box36647_11_gram471_left := by decide +kernel

def box36647_11_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram470_left 0 0 4 6 (-174423483979418) true).map Grid.toRows)
def box36647_11_gram471_right : Option (Grid 11) := box36647_11_gram471_rightRows.map Grid.ofRows
theorem box36647_11_gram471_right_eq : splitChild? row36647Orientation.signs box36647_11_gram470_left 0 0 4 6 (-174423483979418) true = box36647_11_gram471_right := by decide +kernel

def box36647_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram471_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_11_gram472_run0 : Option (Grid 11) := box36647_11_gram472_run0Rows.map Grid.ofRows
theorem box36647_11_gram472_run0_eq : (box36647_11_gram471_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_11_gram472_run0 := by decide +kernel

theorem box36647_11_gram472_run : box36647_11_gram471_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_11_gram472_run0 :=
  box36647_11_gram472_run0_eq

def box36647_11_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram472_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
def box36647_11_gram472_left : Option (Grid 11) := box36647_11_gram472_leftRows.map Grid.ofRows
theorem box36647_11_gram472_left_eq : splitChild? row36647Orientation.signs box36647_11_gram472_run0 0 0 5 6 (124518222493661) false = box36647_11_gram472_left := by decide +kernel

def box36647_11_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram472_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
def box36647_11_gram472_right : Option (Grid 11) := box36647_11_gram472_rightRows.map Grid.ofRows
theorem box36647_11_gram472_right_eq : splitChild? row36647Orientation.signs box36647_11_gram472_run0 0 0 5 6 (124518222493661) true = box36647_11_gram472_right := by decide +kernel

theorem box36647_11_gram516_run : box36647_11_gram470_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram470_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram470_right

def box36647_11_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram470_right 0 0 4 6 (-174423483979418) false).map Grid.toRows)
def box36647_11_gram516_left : Option (Grid 11) := box36647_11_gram516_leftRows.map Grid.ofRows
theorem box36647_11_gram516_left_eq : splitChild? row36647Orientation.signs box36647_11_gram470_right 0 0 4 6 (-174423483979418) false = box36647_11_gram516_left := by decide +kernel

def box36647_11_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram470_right 0 0 4 6 (-174423483979418) true).map Grid.toRows)
def box36647_11_gram516_right : Option (Grid 11) := box36647_11_gram516_rightRows.map Grid.ofRows
theorem box36647_11_gram516_right_eq : splitChild? row36647Orientation.signs box36647_11_gram470_right 0 0 4 6 (-174423483979418) true = box36647_11_gram516_right := by decide +kernel

def box36647_11_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram516_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_11_gram517_run0 : Option (Grid 11) := box36647_11_gram517_run0Rows.map Grid.ofRows
theorem box36647_11_gram517_run0_eq : (box36647_11_gram516_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram517_run0 := by decide +kernel

theorem box36647_11_gram517_run : box36647_11_gram516_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram517_run0 :=
  box36647_11_gram517_run0_eq

def box36647_11_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram517_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
def box36647_11_gram517_left : Option (Grid 11) := box36647_11_gram517_leftRows.map Grid.ofRows
theorem box36647_11_gram517_left_eq : splitChild? row36647Orientation.signs box36647_11_gram517_run0 0 0 5 6 (124518222493661) false = box36647_11_gram517_left := by decide +kernel

def box36647_11_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram517_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
def box36647_11_gram517_right : Option (Grid 11) := box36647_11_gram517_rightRows.map Grid.ofRows
theorem box36647_11_gram517_right_eq : splitChild? row36647Orientation.signs box36647_11_gram517_run0 0 0 5 6 (124518222493661) true = box36647_11_gram517_right := by decide +kernel

def box36647_11_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram517_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_11_gram518_run0 : Option (Grid 11) := box36647_11_gram518_run0Rows.map Grid.ofRows
theorem box36647_11_gram518_run0_eq : (box36647_11_gram517_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_11_gram518_run0 := by decide +kernel

theorem box36647_11_gram518_run : box36647_11_gram517_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_11_gram518_run0 :=
  box36647_11_gram518_run0_eq

def box36647_11_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram518_run0 0 0 4 5 (87089276379343) false).map Grid.toRows)
def box36647_11_gram518_left : Option (Grid 11) := box36647_11_gram518_leftRows.map Grid.ofRows
theorem box36647_11_gram518_left_eq : splitChild? row36647Orientation.signs box36647_11_gram518_run0 0 0 4 5 (87089276379343) false = box36647_11_gram518_left := by decide +kernel

def box36647_11_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram518_run0 0 0 4 5 (87089276379343) true).map Grid.toRows)
def box36647_11_gram518_right : Option (Grid 11) := box36647_11_gram518_rightRows.map Grid.ofRows
theorem box36647_11_gram518_right_eq : splitChild? row36647Orientation.signs box36647_11_gram518_run0 0 0 4 5 (87089276379343) true = box36647_11_gram518_right := by decide +kernel

def box36647_11_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_11_gram632_run0 : Option (Grid 11) := box36647_11_gram632_run0Rows.map Grid.ofRows
theorem box36647_11_gram632_run0_eq : (box36647_11_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_11_gram632_run0 := by decide +kernel

theorem box36647_11_gram632_run : box36647_11_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_11_gram632_run0 :=
  box36647_11_gram632_run0_eq

def box36647_11_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_run0 0 0 4 6 (-99565591750783) false).map Grid.toRows)
def box36647_11_gram632_left : Option (Grid 11) := box36647_11_gram632_leftRows.map Grid.ofRows
theorem box36647_11_gram632_left_eq : splitChild? row36647Orientation.signs box36647_11_gram632_run0 0 0 4 6 (-99565591750783) false = box36647_11_gram632_left := by decide +kernel

def box36647_11_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_run0 0 0 4 6 (-99565591750783) true).map Grid.toRows)
def box36647_11_gram632_right : Option (Grid 11) := box36647_11_gram632_rightRows.map Grid.ofRows
theorem box36647_11_gram632_right_eq : splitChild? row36647Orientation.signs box36647_11_gram632_run0 0 0 4 6 (-99565591750783) true = box36647_11_gram632_right := by decide +kernel

theorem box36647_11_gram633_run : box36647_11_gram632_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram632_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram632_left

def box36647_11_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_left 0 0 5 6 (99565591750783) false).map Grid.toRows)
def box36647_11_gram633_left : Option (Grid 11) := box36647_11_gram633_leftRows.map Grid.ofRows
theorem box36647_11_gram633_left_eq : splitChild? row36647Orientation.signs box36647_11_gram632_left 0 0 5 6 (99565591750783) false = box36647_11_gram633_left := by decide +kernel

def box36647_11_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_left 0 0 5 6 (99565591750783) true).map Grid.toRows)
def box36647_11_gram633_right : Option (Grid 11) := box36647_11_gram633_rightRows.map Grid.ofRows
theorem box36647_11_gram633_right_eq : splitChild? row36647Orientation.signs box36647_11_gram632_left 0 0 5 6 (99565591750783) true = box36647_11_gram633_right := by decide +kernel

def box36647_11_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram633_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_11_gram634_run0 : Option (Grid 11) := box36647_11_gram634_run0Rows.map Grid.ofRows
theorem box36647_11_gram634_run0_eq : (box36647_11_gram633_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_11_gram634_run0 := by decide +kernel

theorem box36647_11_gram634_run : box36647_11_gram633_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_11_gram634_run0 :=
  box36647_11_gram634_run0_eq

def box36647_11_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram634_run0 0 0 4 5 (149470853236539) false).map Grid.toRows)
def box36647_11_gram634_left : Option (Grid 11) := box36647_11_gram634_leftRows.map Grid.ofRows
theorem box36647_11_gram634_left_eq : splitChild? row36647Orientation.signs box36647_11_gram634_run0 0 0 4 5 (149470853236539) false = box36647_11_gram634_left := by decide +kernel

def box36647_11_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram634_run0 0 0 4 5 (149470853236539) true).map Grid.toRows)
def box36647_11_gram634_right : Option (Grid 11) := box36647_11_gram634_rightRows.map Grid.ofRows
theorem box36647_11_gram634_right_eq : splitChild? row36647Orientation.signs box36647_11_gram634_run0 0 0 4 5 (149470853236539) true = box36647_11_gram634_right := by decide +kernel

def box36647_11_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram634_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_11_gram635_run0 : Option (Grid 11) := box36647_11_gram635_run0Rows.map Grid.ofRows
theorem box36647_11_gram635_run0_eq : (box36647_11_gram634_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_11_gram635_run0 := by decide +kernel

theorem box36647_11_gram635_run : box36647_11_gram634_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_11_gram635_run0 :=
  box36647_11_gram635_run0_eq

def box36647_11_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram635_run0 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram635_left : Option (Grid 11) := box36647_11_gram635_leftRows.map Grid.ofRows
theorem box36647_11_gram635_left_eq : splitChild? row36647Orientation.signs box36647_11_gram635_run0 0 0 4 6 (-149470853236540) false = box36647_11_gram635_left := by decide +kernel

def box36647_11_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram635_run0 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram635_right : Option (Grid 11) := box36647_11_gram635_rightRows.map Grid.ofRows
theorem box36647_11_gram635_right_eq : splitChild? row36647Orientation.signs box36647_11_gram635_run0 0 0 4 6 (-149470853236540) true = box36647_11_gram635_right := by decide +kernel

def box36647_11_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram635_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_11_gram636_run0 : Option (Grid 11) := box36647_11_gram636_run0Rows.map Grid.ofRows
theorem box36647_11_gram636_run0_eq : (box36647_11_gram635_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram636_run0 := by decide +kernel

theorem box36647_11_gram636_run : box36647_11_gram635_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram636_run0 :=
  box36647_11_gram636_run0_eq

def box36647_11_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram636_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
def box36647_11_gram636_left : Option (Grid 11) := box36647_11_gram636_leftRows.map Grid.ofRows
theorem box36647_11_gram636_left_eq : splitChild? row36647Orientation.signs box36647_11_gram636_run0 0 0 5 6 (49660330265026) false = box36647_11_gram636_left := by decide +kernel

def box36647_11_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram636_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
def box36647_11_gram636_right : Option (Grid 11) := box36647_11_gram636_rightRows.map Grid.ofRows
theorem box36647_11_gram636_right_eq : splitChild? row36647Orientation.signs box36647_11_gram636_run0 0 0 5 6 (49660330265026) true = box36647_11_gram636_right := by decide +kernel

theorem box36647_11_gram648_run : box36647_11_gram636_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram636_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram636_right

def box36647_11_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram636_right 0 0 5 6 (74612961007904) false).map Grid.toRows)
def box36647_11_gram648_left : Option (Grid 11) := box36647_11_gram648_leftRows.map Grid.ofRows
theorem box36647_11_gram648_left_eq : splitChild? row36647Orientation.signs box36647_11_gram636_right 0 0 5 6 (74612961007904) false = box36647_11_gram648_left := by decide +kernel

def box36647_11_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram636_right 0 0 5 6 (74612961007904) true).map Grid.toRows)
def box36647_11_gram648_right : Option (Grid 11) := box36647_11_gram648_rightRows.map Grid.ofRows
theorem box36647_11_gram648_right_eq : splitChild? row36647Orientation.signs box36647_11_gram636_right 0 0 5 6 (74612961007904) true = box36647_11_gram648_right := by decide +kernel

def box36647_11_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram648_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_11_gram649_run0 : Option (Grid 11) := box36647_11_gram649_run0Rows.map Grid.ofRows
theorem box36647_11_gram649_run0_eq : (box36647_11_gram648_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_11_gram649_run0 := by decide +kernel

theorem box36647_11_gram649_run : box36647_11_gram648_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_11_gram649_run0 :=
  box36647_11_gram649_run0_eq

def box36647_11_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram649_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
def box36647_11_gram649_left : Option (Grid 11) := box36647_11_gram649_leftRows.map Grid.ofRows
theorem box36647_11_gram649_left_eq : splitChild? row36647Orientation.signs box36647_11_gram649_run0 0 0 4 5 (124518222493661) false = box36647_11_gram649_left := by decide +kernel

def box36647_11_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram649_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
def box36647_11_gram649_right : Option (Grid 11) := box36647_11_gram649_rightRows.map Grid.ofRows
theorem box36647_11_gram649_right_eq : splitChild? row36647Orientation.signs box36647_11_gram649_run0 0 0 4 5 (124518222493661) true = box36647_11_gram649_right := by decide +kernel

def box36647_11_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram648_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_11_gram686_run0 : Option (Grid 11) := box36647_11_gram686_run0Rows.map Grid.ofRows
theorem box36647_11_gram686_run0_eq : (box36647_11_gram648_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram686_run0 := by decide +kernel

theorem box36647_11_gram686_run : box36647_11_gram648_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram686_run0 :=
  box36647_11_gram686_run0_eq

def box36647_11_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram686_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
def box36647_11_gram686_left : Option (Grid 11) := box36647_11_gram686_leftRows.map Grid.ofRows
theorem box36647_11_gram686_left_eq : splitChild? row36647Orientation.signs box36647_11_gram686_run0 0 0 4 5 (124518222493661) false = box36647_11_gram686_left := by decide +kernel

def box36647_11_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram686_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
def box36647_11_gram686_right : Option (Grid 11) := box36647_11_gram686_rightRows.map Grid.ofRows
theorem box36647_11_gram686_right_eq : splitChild? row36647Orientation.signs box36647_11_gram686_run0 0 0 4 5 (124518222493661) true = box36647_11_gram686_right := by decide +kernel

def box36647_11_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram634_right.bind (run row36647Orientation.signs 8 0x2150954150419154a451405195415041))).map Grid.toRows)
def box36647_11_gram740_run0 : Option (Grid 11) := box36647_11_gram740_run0Rows.map Grid.ofRows
theorem box36647_11_gram740_run0_eq : (box36647_11_gram634_right.bind (run row36647Orientation.signs 8 0x2150954150419154a451405195415041)) = box36647_11_gram740_run0 := by decide +kernel

theorem box36647_11_gram740_run : box36647_11_gram634_right.bind (run row36647Orientation.signs 8 0x2150954150419154a451405195415041) = box36647_11_gram740_run0 :=
  box36647_11_gram740_run0_eq

def box36647_11_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram740_run0 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram740_left : Option (Grid 11) := box36647_11_gram740_leftRows.map Grid.ofRows
theorem box36647_11_gram740_left_eq : splitChild? row36647Orientation.signs box36647_11_gram740_run0 0 0 4 6 (-149470853236540) false = box36647_11_gram740_left := by decide +kernel

def box36647_11_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram740_run0 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram740_right : Option (Grid 11) := box36647_11_gram740_rightRows.map Grid.ofRows
theorem box36647_11_gram740_right_eq : splitChild? row36647Orientation.signs box36647_11_gram740_run0 0 0 4 6 (-149470853236540) true = box36647_11_gram740_right := by decide +kernel

def box36647_11_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram740_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_11_gram741_run0 : Option (Grid 11) := box36647_11_gram741_run0Rows.map Grid.ofRows
theorem box36647_11_gram741_run0_eq : (box36647_11_gram740_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_11_gram741_run0 := by decide +kernel

theorem box36647_11_gram741_run : box36647_11_gram740_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_11_gram741_run0 :=
  box36647_11_gram741_run0_eq

def box36647_11_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram741_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
def box36647_11_gram741_left : Option (Grid 11) := box36647_11_gram741_leftRows.map Grid.ofRows
theorem box36647_11_gram741_left_eq : splitChild? row36647Orientation.signs box36647_11_gram741_run0 0 0 5 6 (49660330265026) false = box36647_11_gram741_left := by decide +kernel

def box36647_11_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram741_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
def box36647_11_gram741_right : Option (Grid 11) := box36647_11_gram741_rightRows.map Grid.ofRows
theorem box36647_11_gram741_right_eq : splitChild? row36647Orientation.signs box36647_11_gram741_run0 0 0 5 6 (49660330265026) true = box36647_11_gram741_right := by decide +kernel

theorem box36647_11_gram777_run : box36647_11_gram633_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram633_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram633_right

def box36647_11_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram633_right 0 0 4 5 (149470853236539) false).map Grid.toRows)
def box36647_11_gram777_left : Option (Grid 11) := box36647_11_gram777_leftRows.map Grid.ofRows
theorem box36647_11_gram777_left_eq : splitChild? row36647Orientation.signs box36647_11_gram633_right 0 0 4 5 (149470853236539) false = box36647_11_gram777_left := by decide +kernel

def box36647_11_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram633_right 0 0 4 5 (149470853236539) true).map Grid.toRows)
def box36647_11_gram777_right : Option (Grid 11) := box36647_11_gram777_rightRows.map Grid.ofRows
theorem box36647_11_gram777_right_eq : splitChild? row36647Orientation.signs box36647_11_gram633_right 0 0 4 5 (149470853236539) true = box36647_11_gram777_right := by decide +kernel

theorem box36647_11_gram778_run : box36647_11_gram777_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram777_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram777_left

def box36647_11_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram777_left 0 0 4 6 (-149470853236540) false).map Grid.toRows)
def box36647_11_gram778_left : Option (Grid 11) := box36647_11_gram778_leftRows.map Grid.ofRows
theorem box36647_11_gram778_left_eq : splitChild? row36647Orientation.signs box36647_11_gram777_left 0 0 4 6 (-149470853236540) false = box36647_11_gram778_left := by decide +kernel

def box36647_11_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram777_left 0 0 4 6 (-149470853236540) true).map Grid.toRows)
def box36647_11_gram778_right : Option (Grid 11) := box36647_11_gram778_rightRows.map Grid.ofRows
theorem box36647_11_gram778_right_eq : splitChild? row36647Orientation.signs box36647_11_gram777_left 0 0 4 6 (-149470853236540) true = box36647_11_gram778_right := by decide +kernel

def box36647_11_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram778_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_11_gram779_run0 : Option (Grid 11) := box36647_11_gram779_run0Rows.map Grid.ofRows
theorem box36647_11_gram779_run0_eq : (box36647_11_gram778_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram779_run0 := by decide +kernel

theorem box36647_11_gram779_run : box36647_11_gram778_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram779_run0 :=
  box36647_11_gram779_run0_eq

def box36647_11_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram779_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
def box36647_11_gram779_left : Option (Grid 11) := box36647_11_gram779_leftRows.map Grid.ofRows
theorem box36647_11_gram779_left_eq : splitChild? row36647Orientation.signs box36647_11_gram779_run0 0 0 5 6 (149470853236539) false = box36647_11_gram779_left := by decide +kernel

def box36647_11_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram779_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
def box36647_11_gram779_right : Option (Grid 11) := box36647_11_gram779_rightRows.map Grid.ofRows
theorem box36647_11_gram779_right_eq : splitChild? row36647Orientation.signs box36647_11_gram779_run0 0 0 5 6 (149470853236539) true = box36647_11_gram779_right := by decide +kernel

def box36647_11_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram779_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_11_gram780_run0 : Option (Grid 11) := box36647_11_gram780_run0Rows.map Grid.ofRows
theorem box36647_11_gram780_run0_eq : (box36647_11_gram779_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram780_run0 := by decide +kernel

theorem box36647_11_gram780_run : box36647_11_gram779_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram780_run0 :=
  box36647_11_gram780_run0_eq

def box36647_11_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram780_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
def box36647_11_gram780_left : Option (Grid 11) := box36647_11_gram780_leftRows.map Grid.ofRows
theorem box36647_11_gram780_left_eq : splitChild? row36647Orientation.signs box36647_11_gram780_run0 0 0 4 5 (124518222493661) false = box36647_11_gram780_left := by decide +kernel

def box36647_11_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram780_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
def box36647_11_gram780_right : Option (Grid 11) := box36647_11_gram780_rightRows.map Grid.ofRows
theorem box36647_11_gram780_right_eq : splitChild? row36647Orientation.signs box36647_11_gram780_run0 0 0 4 5 (124518222493661) true = box36647_11_gram780_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
