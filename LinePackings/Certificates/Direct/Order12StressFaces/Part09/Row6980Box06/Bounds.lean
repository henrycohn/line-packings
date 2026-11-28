module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box6980_6_start : Option (Grid 12) := box6980_6_startRows.map Grid.ofRows
theorem box6980_6_start_eq : (some (angleStart row6980Pattern row6980Cuts (206004498580110, 206373934487043))) = box6980_6_start := by decide +kernel

def box6980_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_start.bind (run row6980Orientation.signs 4 0x326197859586b083))).map Grid.toRows)
def box6980_6_gram0_run0 : Option (Grid 12) := box6980_6_gram0_run0Rows.map Grid.ofRows
theorem box6980_6_gram0_run0_eq : (box6980_6_start.bind (run row6980Orientation.signs 4 0x326197859586b083)) = box6980_6_gram0_run0 := by decide +kernel

theorem box6980_6_gram0_run : box6980_6_start.bind (run row6980Orientation.signs 4 0x326197859586b083) = box6980_6_gram0_run0 :=
  box6980_6_gram0_run0_eq

def box6980_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram0_run0 0 0 1 5 (-37859502095839) false).map Grid.toRows)
def box6980_6_gram0_left : Option (Grid 12) := box6980_6_gram0_leftRows.map Grid.ofRows
theorem box6980_6_gram0_left_eq : splitChild? row6980Orientation.signs box6980_6_gram0_run0 0 0 1 5 (-37859502095839) false = box6980_6_gram0_left := by decide +kernel

def box6980_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram0_run0 0 0 1 5 (-37859502095839) true).map Grid.toRows)
def box6980_6_gram0_right : Option (Grid 12) := box6980_6_gram0_rightRows.map Grid.ofRows
theorem box6980_6_gram0_right_eq : splitChild? row6980Orientation.signs box6980_6_gram0_run0 0 0 1 5 (-37859502095839) true = box6980_6_gram0_right := by decide +kernel

def box6980_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram0_right.bind (run row6980Orientation.signs 8 0x5170706376212130321032612130321050727261326121303210326121303210326121303210))).map Grid.toRows)
def box6980_6_gram10_run0 : Option (Grid 12) := box6980_6_gram10_run0Rows.map Grid.ofRows
theorem box6980_6_gram10_run0_eq : (box6980_6_gram0_right.bind (run row6980Orientation.signs 8 0x5170706376212130321032612130321050727261326121303210326121303210326121303210)) = box6980_6_gram10_run0 := by decide +kernel

def box6980_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram10_run0.bind (run row6980Orientation.signs 8 0x51707063762121303210326121303210507272613261))).map Grid.toRows)
def box6980_6_gram10_run8 : Option (Grid 12) := box6980_6_gram10_run8Rows.map Grid.ofRows
theorem box6980_6_gram10_run8_eq : (box6980_6_gram10_run0.bind (run row6980Orientation.signs 8 0x51707063762121303210326121303210507272613261)) = box6980_6_gram10_run8 := by decide +kernel

def box6980_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram10_run8.bind (run row6980Orientation.signs 3 0x517070637621))).map Grid.toRows)
def box6980_6_gram10_run16 : Option (Grid 12) := box6980_6_gram10_run16Rows.map Grid.ofRows
theorem box6980_6_gram10_run16_eq : (box6980_6_gram10_run8.bind (run row6980Orientation.signs 3 0x517070637621)) = box6980_6_gram10_run16 := by decide +kernel

theorem box6980_6_gram10_run : box6980_6_gram0_right.bind (run row6980Orientation.signs 19 0x5170706376212130321032612130321050727261326121303210326121303210326121303210) = box6980_6_gram10_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x5170706376212130321032612130321050727261326121303210326121303210326121303210 box6980_6_gram10_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x51707063762121303210326121303210507272613261 box6980_6_gram10_run8_eq (box6980_6_gram10_run16_eq))

def box6980_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram10_run16 0 0 3 4 (113219021286510) false).map Grid.toRows)
def box6980_6_gram10_left : Option (Grid 12) := box6980_6_gram10_leftRows.map Grid.ofRows
theorem box6980_6_gram10_left_eq : splitChild? row6980Orientation.signs box6980_6_gram10_run16 0 0 3 4 (113219021286510) false = box6980_6_gram10_left := by decide +kernel

def box6980_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram10_run16 0 0 3 4 (113219021286510) true).map Grid.toRows)
def box6980_6_gram10_right : Option (Grid 12) := box6980_6_gram10_rightRows.map Grid.ofRows
theorem box6980_6_gram10_right_eq : splitChild? row6980Orientation.signs box6980_6_gram10_run16 0 0 3 4 (113219021286510) true = box6980_6_gram10_right := by decide +kernel

theorem box6980_6_gram11_run : box6980_6_gram10_left.bind (run row6980Orientation.signs 0 0x0) = box6980_6_gram10_left :=
  run_from_zero row6980Orientation.signs 0 box6980_6_gram10_left

def box6980_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram10_left 0 0 1 5 (25265237203520) false).map Grid.toRows)
def box6980_6_gram11_left : Option (Grid 12) := box6980_6_gram11_leftRows.map Grid.ofRows
theorem box6980_6_gram11_left_eq : splitChild? row6980Orientation.signs box6980_6_gram10_left 0 0 1 5 (25265237203520) false = box6980_6_gram11_left := by decide +kernel

def box6980_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram10_left 0 0 1 5 (25265237203520) true).map Grid.toRows)
def box6980_6_gram11_right : Option (Grid 12) := box6980_6_gram11_rightRows.map Grid.ofRows
theorem box6980_6_gram11_right_eq : splitChild? row6980Orientation.signs box6980_6_gram10_left 0 0 1 5 (25265237203520) true = box6980_6_gram11_right := by decide +kernel

theorem box6980_6_gram12_run : box6980_6_gram11_left.bind (run row6980Orientation.signs 0 0x0) = box6980_6_gram11_left :=
  run_from_zero row6980Orientation.signs 0 box6980_6_gram11_left

def box6980_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram11_left 0 0 3 5 (-77722186654860) false).map Grid.toRows)
def box6980_6_gram12_left : Option (Grid 12) := box6980_6_gram12_leftRows.map Grid.ofRows
theorem box6980_6_gram12_left_eq : splitChild? row6980Orientation.signs box6980_6_gram11_left 0 0 3 5 (-77722186654860) false = box6980_6_gram12_left := by decide +kernel

def box6980_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram11_left 0 0 3 5 (-77722186654860) true).map Grid.toRows)
def box6980_6_gram12_right : Option (Grid 12) := box6980_6_gram12_rightRows.map Grid.ofRows
theorem box6980_6_gram12_right_eq : splitChild? row6980Orientation.signs box6980_6_gram11_left 0 0 3 5 (-77722186654860) true = box6980_6_gram12_right := by decide +kernel

def box6980_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram12_left.bind (run row6980Orientation.signs 8 0x70637251762121707251217051637251))).map Grid.toRows)
def box6980_6_gram13_run0 : Option (Grid 12) := box6980_6_gram13_run0Rows.map Grid.ofRows
theorem box6980_6_gram13_run0_eq : (box6980_6_gram12_left.bind (run row6980Orientation.signs 8 0x70637251762121707251217051637251)) = box6980_6_gram13_run0 := by decide +kernel

theorem box6980_6_gram13_run : box6980_6_gram12_left.bind (run row6980Orientation.signs 8 0x70637251762121707251217051637251) = box6980_6_gram13_run0 :=
  box6980_6_gram13_run0_eq

def box6980_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram13_run0 0 0 3 4 (66641564686244) false).map Grid.toRows)
def box6980_6_gram13_left : Option (Grid 12) := box6980_6_gram13_leftRows.map Grid.ofRows
theorem box6980_6_gram13_left_eq : splitChild? row6980Orientation.signs box6980_6_gram13_run0 0 0 3 4 (66641564686244) false = box6980_6_gram13_left := by decide +kernel

def box6980_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram13_run0 0 0 3 4 (66641564686244) true).map Grid.toRows)
def box6980_6_gram13_right : Option (Grid 12) := box6980_6_gram13_rightRows.map Grid.ofRows
theorem box6980_6_gram13_right_eq : splitChild? row6980Orientation.signs box6980_6_gram13_run0 0 0 3 4 (66641564686244) true = box6980_6_gram13_right := by decide +kernel

def box6980_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram13_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
def box6980_6_gram14_run0 : Option (Grid 12) := box6980_6_gram14_run0Rows.map Grid.ofRows
theorem box6980_6_gram14_run0_eq : (box6980_6_gram13_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_6_gram14_run0 := by decide +kernel

theorem box6980_6_gram14_run : box6980_6_gram13_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_6_gram14_run0 :=
  box6980_6_gram14_run0_eq

def box6980_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram14_run0 0 0 1 5 (-6958847151316) false).map Grid.toRows)
def box6980_6_gram14_left : Option (Grid 12) := box6980_6_gram14_leftRows.map Grid.ofRows
theorem box6980_6_gram14_left_eq : splitChild? row6980Orientation.signs box6980_6_gram14_run0 0 0 1 5 (-6958847151316) false = box6980_6_gram14_left := by decide +kernel

def box6980_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram14_run0 0 0 1 5 (-6958847151316) true).map Grid.toRows)
def box6980_6_gram14_right : Option (Grid 12) := box6980_6_gram14_rightRows.map Grid.ofRows
theorem box6980_6_gram14_right_eq : splitChild? row6980Orientation.signs box6980_6_gram14_run0 0 0 1 5 (-6958847151316) true = box6980_6_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
