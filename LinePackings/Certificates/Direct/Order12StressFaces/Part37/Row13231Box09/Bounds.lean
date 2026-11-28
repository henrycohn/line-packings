module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box13231_9_start : Option (Grid 12) := box13231_9_startRows.map Grid.ofRows
theorem box13231_9_start_eq : (some (angleStart row13231Pattern row13231Cuts (207112806300908, 207482242207841))) = box13231_9_start := by decide +kernel

def box13231_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697))).map Grid.toRows)
def box13231_9_gram0_run0 : Option (Grid 12) := box13231_9_gram0_run0Rows.map Grid.ofRows
theorem box13231_9_gram0_run0_eq : (box13231_9_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697)) = box13231_9_gram0_run0 := by decide +kernel

theorem box13231_9_gram0_run : box13231_9_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697) = box13231_9_gram0_run0 :=
  box13231_9_gram0_run0_eq

def box13231_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram0_run0 0 0 4 7 (-115399824534878) false).map Grid.toRows)
def box13231_9_gram0_left : Option (Grid 12) := box13231_9_gram0_leftRows.map Grid.ofRows
theorem box13231_9_gram0_left_eq : splitChild? row13231Orientation.signs box13231_9_gram0_run0 0 0 4 7 (-115399824534878) false = box13231_9_gram0_left := by decide +kernel

def box13231_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram0_run0 0 0 4 7 (-115399824534878) true).map Grid.toRows)
def box13231_9_gram0_right : Option (Grid 12) := box13231_9_gram0_rightRows.map Grid.ofRows
theorem box13231_9_gram0_right_eq : splitChild? row13231Orientation.signs box13231_9_gram0_run0 0 0 4 7 (-115399824534878) true = box13231_9_gram0_right := by decide +kernel

theorem box13231_9_gram22_run : box13231_9_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_9_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_9_gram0_right

def box13231_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram0_right 0 0 3 4 (113417175218204) false).map Grid.toRows)
def box13231_9_gram22_left : Option (Grid 12) := box13231_9_gram22_leftRows.map Grid.ofRows
theorem box13231_9_gram22_left_eq : splitChild? row13231Orientation.signs box13231_9_gram0_right 0 0 3 4 (113417175218204) false = box13231_9_gram22_left := by decide +kernel

def box13231_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram0_right 0 0 3 4 (113417175218204) true).map Grid.toRows)
def box13231_9_gram22_right : Option (Grid 12) := box13231_9_gram22_rightRows.map Grid.ofRows
theorem box13231_9_gram22_right_eq : splitChild? row13231Orientation.signs box13231_9_gram0_right 0 0 3 4 (113417175218204) true = box13231_9_gram22_right := by decide +kernel

theorem box13231_9_gram23_run : box13231_9_gram22_left.bind (run row13231Orientation.signs 0 0x0) = box13231_9_gram22_left :=
  run_from_zero row13231Orientation.signs 0 box13231_9_gram22_left

def box13231_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram22_left 0 0 4 7 (-69358615698396) false).map Grid.toRows)
def box13231_9_gram23_left : Option (Grid 12) := box13231_9_gram23_leftRows.map Grid.ofRows
theorem box13231_9_gram23_left_eq : splitChild? row13231Orientation.signs box13231_9_gram22_left 0 0 4 7 (-69358615698396) false = box13231_9_gram23_left := by decide +kernel

def box13231_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram22_left 0 0 4 7 (-69358615698396) true).map Grid.toRows)
def box13231_9_gram23_right : Option (Grid 12) := box13231_9_gram23_rightRows.map Grid.ofRows
theorem box13231_9_gram23_right_eq : splitChild? row13231Orientation.signs box13231_9_gram22_left 0 0 4 7 (-69358615698396) true = box13231_9_gram23_right := by decide +kernel

def box13231_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram23_left.bind (run row13231Orientation.signs 1 0x6497))).map Grid.toRows)
def box13231_9_gram24_run0 : Option (Grid 12) := box13231_9_gram24_run0Rows.map Grid.ofRows
theorem box13231_9_gram24_run0_eq : (box13231_9_gram23_left.bind (run row13231Orientation.signs 1 0x6497)) = box13231_9_gram24_run0 := by decide +kernel

theorem box13231_9_gram24_run : box13231_9_gram23_left.bind (run row13231Orientation.signs 1 0x6497) = box13231_9_gram24_run0 :=
  box13231_9_gram24_run0_eq

def box13231_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram24_run0 0 0 3 4 (68367291040059) false).map Grid.toRows)
def box13231_9_gram24_left : Option (Grid 12) := box13231_9_gram24_leftRows.map Grid.ofRows
theorem box13231_9_gram24_left_eq : splitChild? row13231Orientation.signs box13231_9_gram24_run0 0 0 3 4 (68367291040059) false = box13231_9_gram24_left := by decide +kernel

def box13231_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram24_run0 0 0 3 4 (68367291040059) true).map Grid.toRows)
def box13231_9_gram24_right : Option (Grid 12) := box13231_9_gram24_rightRows.map Grid.ofRows
theorem box13231_9_gram24_right_eq : splitChild? row13231Orientation.signs box13231_9_gram24_run0 0 0 3 4 (68367291040059) true = box13231_9_gram24_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
