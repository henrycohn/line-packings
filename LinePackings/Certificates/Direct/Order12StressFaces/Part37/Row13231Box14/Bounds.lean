module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box13231_14_start : Option (Grid 12) := box13231_14_startRows.map Grid.ofRows
theorem box13231_14_start_eq : (some (angleStart row13231Pattern row13231Cuts (208959985835573, 209329421742506))) = box13231_14_start := by decide +kernel

def box13231_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697))).map Grid.toRows)
def box13231_14_gram0_run0 : Option (Grid 12) := box13231_14_gram0_run0Rows.map Grid.ofRows
theorem box13231_14_gram0_run0_eq : (box13231_14_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697)) = box13231_14_gram0_run0 := by decide +kernel

theorem box13231_14_gram0_run : box13231_14_start.bind (run row13231Orientation.signs 6 0x21303210213032102130b697) = box13231_14_gram0_run0 :=
  box13231_14_gram0_run0_eq

def box13231_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram0_run0 0 0 4 7 (-114810394951943) false).map Grid.toRows)
def box13231_14_gram0_left : Option (Grid 12) := box13231_14_gram0_leftRows.map Grid.ofRows
theorem box13231_14_gram0_left_eq : splitChild? row13231Orientation.signs box13231_14_gram0_run0 0 0 4 7 (-114810394951943) false = box13231_14_gram0_left := by decide +kernel

def box13231_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram0_run0 0 0 4 7 (-114810394951943) true).map Grid.toRows)
def box13231_14_gram0_right : Option (Grid 12) := box13231_14_gram0_rightRows.map Grid.ofRows
theorem box13231_14_gram0_right_eq : splitChild? row13231Orientation.signs box13231_14_gram0_run0 0 0 4 7 (-114810394951943) true = box13231_14_gram0_right := by decide +kernel

def box13231_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram0_left.bind (run row13231Orientation.signs 5 0x54b76497758481744371))).map Grid.toRows)
def box13231_14_gram1_run0 : Option (Grid 12) := box13231_14_gram1_run0Rows.map Grid.ofRows
theorem box13231_14_gram1_run0_eq : (box13231_14_gram0_left.bind (run row13231Orientation.signs 5 0x54b76497758481744371)) = box13231_14_gram1_run0 := by decide +kernel

theorem box13231_14_gram1_run : box13231_14_gram0_left.bind (run row13231Orientation.signs 5 0x54b76497758481744371) = box13231_14_gram1_run0 :=
  box13231_14_gram1_run0_eq

def box13231_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram1_run0 0 0 3 4 (80137023369823) false).map Grid.toRows)
def box13231_14_gram1_left : Option (Grid 12) := box13231_14_gram1_leftRows.map Grid.ofRows
theorem box13231_14_gram1_left_eq : splitChild? row13231Orientation.signs box13231_14_gram1_run0 0 0 3 4 (80137023369823) false = box13231_14_gram1_left := by decide +kernel

def box13231_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram1_run0 0 0 3 4 (80137023369823) true).map Grid.toRows)
def box13231_14_gram1_right : Option (Grid 12) := box13231_14_gram1_rightRows.map Grid.ofRows
theorem box13231_14_gram1_right_eq : splitChild? row13231Orientation.signs box13231_14_gram1_run0 0 0 3 4 (80137023369823) true = box13231_14_gram1_right := by decide +kernel

theorem box13231_14_gram20_run : box13231_14_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_14_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_14_gram0_right

def box13231_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram0_right 0 0 3 4 (113890835932555) false).map Grid.toRows)
def box13231_14_gram20_left : Option (Grid 12) := box13231_14_gram20_leftRows.map Grid.ofRows
theorem box13231_14_gram20_left_eq : splitChild? row13231Orientation.signs box13231_14_gram0_right 0 0 3 4 (113890835932555) false = box13231_14_gram20_left := by decide +kernel

def box13231_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram0_right 0 0 3 4 (113890835932555) true).map Grid.toRows)
def box13231_14_gram20_right : Option (Grid 12) := box13231_14_gram20_rightRows.map Grid.ofRows
theorem box13231_14_gram20_right_eq : splitChild? row13231Orientation.signs box13231_14_gram0_right 0 0 3 4 (113890835932555) true = box13231_14_gram20_right := by decide +kernel

theorem box13231_14_gram21_run : box13231_14_gram20_left.bind (run row13231Orientation.signs 0 0x0) = box13231_14_gram20_left :=
  run_from_zero row13231Orientation.signs 0 box13231_14_gram20_left

def box13231_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram20_left 0 0 4 7 (-71794378605327) false).map Grid.toRows)
def box13231_14_gram21_left : Option (Grid 12) := box13231_14_gram21_leftRows.map Grid.ofRows
theorem box13231_14_gram21_left_eq : splitChild? row13231Orientation.signs box13231_14_gram20_left 0 0 4 7 (-71794378605327) false = box13231_14_gram21_left := by decide +kernel

def box13231_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram20_left 0 0 4 7 (-71794378605327) true).map Grid.toRows)
def box13231_14_gram21_right : Option (Grid 12) := box13231_14_gram21_rightRows.map Grid.ofRows
theorem box13231_14_gram21_right_eq : splitChild? row13231Orientation.signs box13231_14_gram20_left 0 0 4 7 (-71794378605327) true = box13231_14_gram21_right := by decide +kernel

def box13231_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram21_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
def box13231_14_gram22_run0 : Option (Grid 12) := box13231_14_gram22_run0Rows.map Grid.ofRows
theorem box13231_14_gram22_run0_eq : (box13231_14_gram21_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_14_gram22_run0 := by decide +kernel

theorem box13231_14_gram22_run : box13231_14_gram21_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_14_gram22_run0 :=
  box13231_14_gram22_run0_eq

def box13231_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram22_run0 0 0 3 4 (71334599095632) false).map Grid.toRows)
def box13231_14_gram22_left : Option (Grid 12) := box13231_14_gram22_leftRows.map Grid.ofRows
theorem box13231_14_gram22_left_eq : splitChild? row13231Orientation.signs box13231_14_gram22_run0 0 0 3 4 (71334599095632) false = box13231_14_gram22_left := by decide +kernel

def box13231_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram22_run0 0 0 3 4 (71334599095632) true).map Grid.toRows)
def box13231_14_gram22_right : Option (Grid 12) := box13231_14_gram22_rightRows.map Grid.ofRows
theorem box13231_14_gram22_right_eq : splitChild? row13231Orientation.signs box13231_14_gram22_run0 0 0 3 4 (71334599095632) true = box13231_14_gram22_right := by decide +kernel

def box13231_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483))).map Grid.toRows)
def box13231_14_gram23_run0 : Option (Grid 12) := box13231_14_gram23_run0Rows.map Grid.ofRows
theorem box13231_14_gram23_run0_eq : (box13231_14_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483)) = box13231_14_gram23_run0 := by decide +kernel

theorem box13231_14_gram23_run : box13231_14_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483) = box13231_14_gram23_run0 :=
  box13231_14_gram23_run0_eq

def box13231_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram23_run0 0 0 4 7 (-93302386778635) false).map Grid.toRows)
def box13231_14_gram23_left : Option (Grid 12) := box13231_14_gram23_leftRows.map Grid.ofRows
theorem box13231_14_gram23_left_eq : splitChild? row13231Orientation.signs box13231_14_gram23_run0 0 0 4 7 (-93302386778635) false = box13231_14_gram23_left := by decide +kernel

def box13231_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram23_run0 0 0 4 7 (-93302386778635) true).map Grid.toRows)
def box13231_14_gram23_right : Option (Grid 12) := box13231_14_gram23_rightRows.map Grid.ofRows
theorem box13231_14_gram23_right_eq : splitChild? row13231Orientation.signs box13231_14_gram23_run0 0 0 4 7 (-93302386778635) true = box13231_14_gram23_right := by decide +kernel

def box13231_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram22_right.bind (run row13231Orientation.signs 1 0x42b3))).map Grid.toRows)
def box13231_14_gram54_run0 : Option (Grid 12) := box13231_14_gram54_run0Rows.map Grid.ofRows
theorem box13231_14_gram54_run0_eq : (box13231_14_gram22_right.bind (run row13231Orientation.signs 1 0x42b3)) = box13231_14_gram54_run0 := by decide +kernel

theorem box13231_14_gram54_run : box13231_14_gram22_right.bind (run row13231Orientation.signs 1 0x42b3) = box13231_14_gram54_run0 :=
  box13231_14_gram54_run0_eq

def box13231_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram54_run0 0 0 4 7 (-93302386778635) false).map Grid.toRows)
def box13231_14_gram54_left : Option (Grid 12) := box13231_14_gram54_leftRows.map Grid.ofRows
theorem box13231_14_gram54_left_eq : splitChild? row13231Orientation.signs box13231_14_gram54_run0 0 0 4 7 (-93302386778635) false = box13231_14_gram54_left := by decide +kernel

def box13231_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram54_run0 0 0 4 7 (-93302386778635) true).map Grid.toRows)
def box13231_14_gram54_right : Option (Grid 12) := box13231_14_gram54_rightRows.map Grid.ofRows
theorem box13231_14_gram54_right_eq : splitChild? row13231Orientation.signs box13231_14_gram54_run0 0 0 4 7 (-93302386778635) true = box13231_14_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
