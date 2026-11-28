module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box13231_11_start : Option (Grid 12) := box13231_11_startRows.map Grid.ofRows
theorem box13231_11_start_eq : (some (angleStart row13231Pattern row13231Cuts (207851678114774, 208221114021707))) = box13231_11_start := by decide +kernel

def box13231_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_start.bind (run row13231Orientation.signs 7 0x21303210213032102130b697b853))).map Grid.toRows)
def box13231_11_gram0_run0 : Option (Grid 12) := box13231_11_gram0_run0Rows.map Grid.ofRows
theorem box13231_11_gram0_run0_eq : (box13231_11_start.bind (run row13231Orientation.signs 7 0x21303210213032102130b697b853)) = box13231_11_gram0_run0 := by decide +kernel

theorem box13231_11_gram0_run : box13231_11_start.bind (run row13231Orientation.signs 7 0x21303210213032102130b697b853) = box13231_11_gram0_run0 :=
  box13231_11_gram0_run0_eq

def box13231_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram0_run0 0 0 4 7 (-116026646068587) false).map Grid.toRows)
def box13231_11_gram0_left : Option (Grid 12) := box13231_11_gram0_leftRows.map Grid.ofRows
theorem box13231_11_gram0_left_eq : splitChild? row13231Orientation.signs box13231_11_gram0_run0 0 0 4 7 (-116026646068587) false = box13231_11_gram0_left := by decide +kernel

def box13231_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram0_run0 0 0 4 7 (-116026646068587) true).map Grid.toRows)
def box13231_11_gram0_right : Option (Grid 12) := box13231_11_gram0_rightRows.map Grid.ofRows
theorem box13231_11_gram0_right_eq : splitChild? row13231Orientation.signs box13231_11_gram0_run0 0 0 4 7 (-116026646068587) true = box13231_11_gram0_right := by decide +kernel

theorem box13231_11_gram20_run : box13231_11_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_11_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_11_gram0_right

def box13231_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram0_right 0 0 3 4 (113624103092562) false).map Grid.toRows)
def box13231_11_gram20_left : Option (Grid 12) := box13231_11_gram20_leftRows.map Grid.ofRows
theorem box13231_11_gram20_left_eq : splitChild? row13231Orientation.signs box13231_11_gram0_right 0 0 3 4 (113624103092562) false = box13231_11_gram20_left := by decide +kernel

def box13231_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram0_right 0 0 3 4 (113624103092562) true).map Grid.toRows)
def box13231_11_gram20_right : Option (Grid 12) := box13231_11_gram20_rightRows.map Grid.ofRows
theorem box13231_11_gram20_right_eq : splitChild? row13231Orientation.signs box13231_11_gram0_right 0 0 3 4 (113624103092562) true = box13231_11_gram20_right := by decide +kernel

theorem box13231_11_gram21_run : box13231_11_gram20_left.bind (run row13231Orientation.signs 0 0x0) = box13231_11_gram20_left :=
  run_from_zero row13231Orientation.signs 0 box13231_11_gram20_left

def box13231_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram20_left 0 0 4 7 (-70761308236843) false).map Grid.toRows)
def box13231_11_gram21_left : Option (Grid 12) := box13231_11_gram21_leftRows.map Grid.ofRows
theorem box13231_11_gram21_left_eq : splitChild? row13231Orientation.signs box13231_11_gram20_left 0 0 4 7 (-70761308236843) false = box13231_11_gram21_left := by decide +kernel

def box13231_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram20_left 0 0 4 7 (-70761308236843) true).map Grid.toRows)
def box13231_11_gram21_right : Option (Grid 12) := box13231_11_gram21_rightRows.map Grid.ofRows
theorem box13231_11_gram21_right_eq : splitChild? row13231Orientation.signs box13231_11_gram20_left 0 0 4 7 (-70761308236843) true = box13231_11_gram21_right := by decide +kernel

def box13231_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram21_left.bind (run row13231Orientation.signs 1 0x6497))).map Grid.toRows)
def box13231_11_gram22_run0 : Option (Grid 12) := box13231_11_gram22_run0Rows.map Grid.ofRows
theorem box13231_11_gram22_run0_eq : (box13231_11_gram21_left.bind (run row13231Orientation.signs 1 0x6497)) = box13231_11_gram22_run0 := by decide +kernel

theorem box13231_11_gram22_run : box13231_11_gram21_left.bind (run row13231Orientation.signs 1 0x6497) = box13231_11_gram22_run0 :=
  box13231_11_gram22_run0_eq

def box13231_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram22_run0 0 0 3 4 (69560036748830) false).map Grid.toRows)
def box13231_11_gram22_left : Option (Grid 12) := box13231_11_gram22_leftRows.map Grid.ofRows
theorem box13231_11_gram22_left_eq : splitChild? row13231Orientation.signs box13231_11_gram22_run0 0 0 3 4 (69560036748830) false = box13231_11_gram22_left := by decide +kernel

def box13231_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram22_run0 0 0 3 4 (69560036748830) true).map Grid.toRows)
def box13231_11_gram22_right : Option (Grid 12) := box13231_11_gram22_rightRows.map Grid.ofRows
theorem box13231_11_gram22_right_eq : splitChild? row13231Orientation.signs box13231_11_gram22_run0 0 0 3 4 (69560036748830) true = box13231_11_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
