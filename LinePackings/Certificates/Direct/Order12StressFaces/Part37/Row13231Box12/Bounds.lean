module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box13231_12_start : Option (Grid 12) := box13231_12_startRows.map Grid.ofRows
theorem box13231_12_start_eq : (some (angleStart row13231Pattern row13231Cuts (208221114021707, 208590549928640))) = box13231_12_start := by decide +kernel

def box13231_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697))).map Grid.toRows)
def box13231_12_gram0_run0 : Option (Grid 12) := box13231_12_gram0_run0Rows.map Grid.ofRows
theorem box13231_12_gram0_run0_eq : (box13231_12_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697)) = box13231_12_gram0_run0 := by decide +kernel

theorem box13231_12_gram0_run : box13231_12_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697) = box13231_12_gram0_run0 :=
  box13231_12_gram0_run0_eq

def box13231_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram0_run0 0 0 4 7 (-115628117891555) false).map Grid.toRows)
def box13231_12_gram0_left : Option (Grid 12) := box13231_12_gram0_leftRows.map Grid.ofRows
theorem box13231_12_gram0_left_eq : splitChild? row13231Orientation.signs box13231_12_gram0_run0 0 0 4 7 (-115628117891555) false = box13231_12_gram0_left := by decide +kernel

def box13231_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram0_run0 0 0 4 7 (-115628117891555) true).map Grid.toRows)
def box13231_12_gram0_right : Option (Grid 12) := box13231_12_gram0_rightRows.map Grid.ofRows
theorem box13231_12_gram0_right_eq : splitChild? row13231Orientation.signs box13231_12_gram0_run0 0 0 4 7 (-115628117891555) true = box13231_12_gram0_right := by decide +kernel

theorem box13231_12_gram20_run : box13231_12_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_12_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_12_gram0_right

def box13231_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram0_right 0 0 3 4 (113718984572452) false).map Grid.toRows)
def box13231_12_gram20_left : Option (Grid 12) := box13231_12_gram20_leftRows.map Grid.ofRows
theorem box13231_12_gram20_left_eq : splitChild? row13231Orientation.signs box13231_12_gram0_right 0 0 3 4 (113718984572452) false = box13231_12_gram20_left := by decide +kernel

def box13231_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram0_right 0 0 3 4 (113718984572452) true).map Grid.toRows)
def box13231_12_gram20_right : Option (Grid 12) := box13231_12_gram20_rightRows.map Grid.ofRows
theorem box13231_12_gram20_right_eq : splitChild? row13231Orientation.signs box13231_12_gram0_right 0 0 3 4 (113718984572452) true = box13231_12_gram20_right := by decide +kernel

theorem box13231_12_gram21_run : box13231_12_gram20_left.bind (run row13231Orientation.signs 0 0x0) = box13231_12_gram20_left :=
  run_from_zero row13231Orientation.signs 0 box13231_12_gram20_left

def box13231_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram20_left 0 0 4 7 (-71108139688007) false).map Grid.toRows)
def box13231_12_gram21_left : Option (Grid 12) := box13231_12_gram21_leftRows.map Grid.ofRows
theorem box13231_12_gram21_left_eq : splitChild? row13231Orientation.signs box13231_12_gram20_left 0 0 4 7 (-71108139688007) false = box13231_12_gram21_left := by decide +kernel

def box13231_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram20_left 0 0 4 7 (-71108139688007) true).map Grid.toRows)
def box13231_12_gram21_right : Option (Grid 12) := box13231_12_gram21_rightRows.map Grid.ofRows
theorem box13231_12_gram21_right_eq : splitChild? row13231Orientation.signs box13231_12_gram20_left 0 0 4 7 (-71108139688007) true = box13231_12_gram21_right := by decide +kernel

def box13231_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram21_left.bind (run row13231Orientation.signs 1 0x7584))).map Grid.toRows)
def box13231_12_gram22_run0 : Option (Grid 12) := box13231_12_gram22_run0Rows.map Grid.ofRows
theorem box13231_12_gram22_run0_eq : (box13231_12_gram21_left.bind (run row13231Orientation.signs 1 0x7584)) = box13231_12_gram22_run0 := by decide +kernel

theorem box13231_12_gram22_run : box13231_12_gram21_left.bind (run row13231Orientation.signs 1 0x7584) = box13231_12_gram22_run0 :=
  box13231_12_gram22_run0_eq

def box13231_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram22_run0 0 0 3 4 (70153573028455) false).map Grid.toRows)
def box13231_12_gram22_left : Option (Grid 12) := box13231_12_gram22_leftRows.map Grid.ofRows
theorem box13231_12_gram22_left_eq : splitChild? row13231Orientation.signs box13231_12_gram22_run0 0 0 3 4 (70153573028455) false = box13231_12_gram22_left := by decide +kernel

def box13231_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram22_run0 0 0 3 4 (70153573028455) true).map Grid.toRows)
def box13231_12_gram22_right : Option (Grid 12) := box13231_12_gram22_rightRows.map Grid.ofRows
theorem box13231_12_gram22_right_eq : splitChild? row13231Orientation.signs box13231_12_gram22_run0 0 0 3 4 (70153573028455) true = box13231_12_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
