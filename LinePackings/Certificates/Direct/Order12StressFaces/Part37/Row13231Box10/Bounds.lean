module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box13231_10_start : Option (Grid 12) := box13231_10_startRows.map Grid.ofRows
theorem box13231_10_start_eq : (some (angleStart row13231Pattern row13231Cuts (207482242207841, 207851678114774))) = box13231_10_start := by decide +kernel

def box13231_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697))).map Grid.toRows)
def box13231_10_gram0_run0 : Option (Grid 12) := box13231_10_gram0_run0Rows.map Grid.ofRows
theorem box13231_10_gram0_run0_eq : (box13231_10_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697)) = box13231_10_gram0_run0 := by decide +kernel

theorem box13231_10_gram0_run : box13231_10_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697) = box13231_10_gram0_run0 :=
  box13231_10_gram0_run0_eq

def box13231_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram0_run0 0 0 4 7 (-116128698489512) false).map Grid.toRows)
def box13231_10_gram0_left : Option (Grid 12) := box13231_10_gram0_leftRows.map Grid.ofRows
theorem box13231_10_gram0_left_eq : splitChild? row13231Orientation.signs box13231_10_gram0_run0 0 0 4 7 (-116128698489512) false = box13231_10_gram0_left := by decide +kernel

def box13231_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram0_run0 0 0 4 7 (-116128698489512) true).map Grid.toRows)
def box13231_10_gram0_right : Option (Grid 12) := box13231_10_gram0_rightRows.map Grid.ofRows
theorem box13231_10_gram0_right_eq : splitChild? row13231Orientation.signs box13231_10_gram0_run0 0 0 4 7 (-116128698489512) true = box13231_10_gram0_right := by decide +kernel

theorem box13231_10_gram18_run : box13231_10_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_10_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_10_gram0_right

def box13231_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram0_right 0 0 3 4 (113523452323222) false).map Grid.toRows)
def box13231_10_gram18_left : Option (Grid 12) := box13231_10_gram18_leftRows.map Grid.ofRows
theorem box13231_10_gram18_left_eq : splitChild? row13231Orientation.signs box13231_10_gram0_right 0 0 3 4 (113523452323222) false = box13231_10_gram18_left := by decide +kernel

def box13231_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram0_right 0 0 3 4 (113523452323222) true).map Grid.toRows)
def box13231_10_gram18_right : Option (Grid 12) := box13231_10_gram18_rightRows.map Grid.ofRows
theorem box13231_10_gram18_right_eq : splitChild? row13231Orientation.signs box13231_10_gram0_right 0 0 3 4 (113523452323222) true = box13231_10_gram18_right := by decide +kernel

theorem box13231_10_gram19_run : box13231_10_gram18_left.bind (run row13231Orientation.signs 0 0x0) = box13231_10_gram18_left :=
  run_from_zero row13231Orientation.signs 0 box13231_10_gram18_left

def box13231_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram18_left 0 0 4 7 (-70267208676881) false).map Grid.toRows)
def box13231_10_gram19_left : Option (Grid 12) := box13231_10_gram19_leftRows.map Grid.ofRows
theorem box13231_10_gram19_left_eq : splitChild? row13231Orientation.signs box13231_10_gram18_left 0 0 4 7 (-70267208676881) false = box13231_10_gram19_left := by decide +kernel

def box13231_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram18_left 0 0 4 7 (-70267208676881) true).map Grid.toRows)
def box13231_10_gram19_right : Option (Grid 12) := box13231_10_gram19_rightRows.map Grid.ofRows
theorem box13231_10_gram19_right_eq : splitChild? row13231Orientation.signs box13231_10_gram18_left 0 0 4 7 (-70267208676881) true = box13231_10_gram19_right := by decide +kernel

def box13231_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram19_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
def box13231_10_gram20_run0 : Option (Grid 12) := box13231_10_gram20_run0Rows.map Grid.ofRows
theorem box13231_10_gram20_run0_eq : (box13231_10_gram19_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_10_gram20_run0 := by decide +kernel

theorem box13231_10_gram20_run : box13231_10_gram19_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_10_gram20_run0 :=
  box13231_10_gram20_run0_eq

def box13231_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram20_run0 0 0 3 4 (68964585593736) false).map Grid.toRows)
def box13231_10_gram20_left : Option (Grid 12) := box13231_10_gram20_leftRows.map Grid.ofRows
theorem box13231_10_gram20_left_eq : splitChild? row13231Orientation.signs box13231_10_gram20_run0 0 0 3 4 (68964585593736) false = box13231_10_gram20_left := by decide +kernel

def box13231_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram20_run0 0 0 3 4 (68964585593736) true).map Grid.toRows)
def box13231_10_gram20_right : Option (Grid 12) := box13231_10_gram20_rightRows.map Grid.ofRows
theorem box13231_10_gram20_right_eq : splitChild? row13231Orientation.signs box13231_10_gram20_run0 0 0 3 4 (68964585593736) true = box13231_10_gram20_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
