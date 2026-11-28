module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box6980_5_start : Option (Grid 12) := box6980_5_startRows.map Grid.ofRows
theorem box6980_5_start_eq : (some (angleStart row6980Pattern row6980Cuts (205635062673177, 206004498580110))) = box6980_5_start := by decide +kernel

def box6980_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_start.bind (run row6980Orientation.signs 4 0x326197859586b083))).map Grid.toRows)
def box6980_5_gram0_run0 : Option (Grid 12) := box6980_5_gram0_run0Rows.map Grid.ofRows
theorem box6980_5_gram0_run0_eq : (box6980_5_start.bind (run row6980Orientation.signs 4 0x326197859586b083)) = box6980_5_gram0_run0 := by decide +kernel

theorem box6980_5_gram0_run : box6980_5_start.bind (run row6980Orientation.signs 4 0x326197859586b083) = box6980_5_gram0_run0 :=
  box6980_5_gram0_run0_eq

def box6980_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram0_run0 0 0 1 5 (-38488029304764) false).map Grid.toRows)
def box6980_5_gram0_left : Option (Grid 12) := box6980_5_gram0_leftRows.map Grid.ofRows
theorem box6980_5_gram0_left_eq : splitChild? row6980Orientation.signs box6980_5_gram0_run0 0 0 1 5 (-38488029304764) false = box6980_5_gram0_left := by decide +kernel

def box6980_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram0_run0 0 0 1 5 (-38488029304764) true).map Grid.toRows)
def box6980_5_gram0_right : Option (Grid 12) := box6980_5_gram0_rightRows.map Grid.ofRows
theorem box6980_5_gram0_right_eq : splitChild? row6980Orientation.signs box6980_5_gram0_run0 0 0 1 5 (-38488029304764) true = box6980_5_gram0_right := by decide +kernel

def box6980_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram0_right.bind (run row6980Orientation.signs 8 0x517021307063326176212130321050727261326121303210326121303210326121303210))).map Grid.toRows)
def box6980_5_gram10_run0 : Option (Grid 12) := box6980_5_gram10_run0Rows.map Grid.ofRows
theorem box6980_5_gram10_run0_eq : (box6980_5_gram0_right.bind (run row6980Orientation.signs 8 0x517021307063326176212130321050727261326121303210326121303210326121303210)) = box6980_5_gram10_run0 := by decide +kernel

def box6980_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram10_run0.bind (run row6980Orientation.signs 8 0x5170213070633261762121303210507272613261))).map Grid.toRows)
def box6980_5_gram10_run8 : Option (Grid 12) := box6980_5_gram10_run8Rows.map Grid.ofRows
theorem box6980_5_gram10_run8_eq : (box6980_5_gram10_run0.bind (run row6980Orientation.signs 8 0x5170213070633261762121303210507272613261)) = box6980_5_gram10_run8 := by decide +kernel

def box6980_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram10_run8.bind (run row6980Orientation.signs 2 0x51702130))).map Grid.toRows)
def box6980_5_gram10_run16 : Option (Grid 12) := box6980_5_gram10_run16Rows.map Grid.ofRows
theorem box6980_5_gram10_run16_eq : (box6980_5_gram10_run8.bind (run row6980Orientation.signs 2 0x51702130)) = box6980_5_gram10_run16 := by decide +kernel

theorem box6980_5_gram10_run : box6980_5_gram0_right.bind (run row6980Orientation.signs 18 0x517021307063326176212130321050727261326121303210326121303210326121303210) = box6980_5_gram10_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x517021307063326176212130321050727261326121303210326121303210326121303210 box6980_5_gram10_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x5170213070633261762121303210507272613261 box6980_5_gram10_run8_eq (box6980_5_gram10_run16_eq))

def box6980_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram10_run16 0 0 3 4 (112494026408898) false).map Grid.toRows)
def box6980_5_gram10_left : Option (Grid 12) := box6980_5_gram10_leftRows.map Grid.ofRows
theorem box6980_5_gram10_left_eq : splitChild? row6980Orientation.signs box6980_5_gram10_run16 0 0 3 4 (112494026408898) false = box6980_5_gram10_left := by decide +kernel

def box6980_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram10_run16 0 0 3 4 (112494026408898) true).map Grid.toRows)
def box6980_5_gram10_right : Option (Grid 12) := box6980_5_gram10_rightRows.map Grid.ofRows
theorem box6980_5_gram10_right_eq : splitChild? row6980Orientation.signs box6980_5_gram10_run16 0 0 3 4 (112494026408898) true = box6980_5_gram10_right := by decide +kernel

theorem box6980_5_gram11_run : box6980_5_gram10_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram10_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram10_left

def box6980_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram10_left 0 0 1 5 (25034355029098) false).map Grid.toRows)
def box6980_5_gram11_left : Option (Grid 12) := box6980_5_gram11_leftRows.map Grid.ofRows
theorem box6980_5_gram11_left_eq : splitChild? row6980Orientation.signs box6980_5_gram10_left 0 0 1 5 (25034355029098) false = box6980_5_gram11_left := by decide +kernel

def box6980_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram10_left 0 0 1 5 (25034355029098) true).map Grid.toRows)
def box6980_5_gram11_right : Option (Grid 12) := box6980_5_gram11_rightRows.map Grid.ofRows
theorem box6980_5_gram11_right_eq : splitChild? row6980Orientation.signs box6980_5_gram10_left 0 0 1 5 (25034355029098) true = box6980_5_gram11_right := by decide +kernel

theorem box6980_5_gram12_run : box6980_5_gram11_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram11_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram11_left

def box6980_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram11_left 0 0 3 5 (-77675387396312) false).map Grid.toRows)
def box6980_5_gram12_left : Option (Grid 12) := box6980_5_gram12_leftRows.map Grid.ofRows
theorem box6980_5_gram12_left_eq : splitChild? row6980Orientation.signs box6980_5_gram11_left 0 0 3 5 (-77675387396312) false = box6980_5_gram12_left := by decide +kernel

def box6980_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram11_left 0 0 3 5 (-77675387396312) true).map Grid.toRows)
def box6980_5_gram12_right : Option (Grid 12) := box6980_5_gram12_rightRows.map Grid.ofRows
theorem box6980_5_gram12_right_eq : splitChild? row6980Orientation.signs box6980_5_gram11_left 0 0 3 5 (-77675387396312) true = box6980_5_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
