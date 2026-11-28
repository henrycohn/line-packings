module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27031_8_start : Option (Grid 12) := box27031_8_startRows.map Grid.ofRows
theorem box27031_8_start_eq : (some (angleStart row27031Pattern row27031Cuts (206743370393976, 207112806300908))) = box27031_8_start := by decide +kernel

def box27031_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_start.bind (run row27031Orientation.signs 8 0x2130421032102130321021303210a083))).map Grid.toRows)
def box27031_8_gram0_run0 : Option (Grid 12) := box27031_8_gram0_run0Rows.map Grid.ofRows
theorem box27031_8_gram0_run0_eq : (box27031_8_start.bind (run row27031Orientation.signs 8 0x2130421032102130321021303210a083)) = box27031_8_gram0_run0 := by decide +kernel

theorem box27031_8_gram0_run : box27031_8_start.bind (run row27031Orientation.signs 8 0x2130421032102130321021303210a083) = box27031_8_gram0_run0 :=
  box27031_8_gram0_run0_eq

def box27031_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_run0 0 0 0 10 (-18720785216550) false).map Grid.toRows)
def box27031_8_gram0_left : Option (Grid 12) := box27031_8_gram0_leftRows.map Grid.ofRows
theorem box27031_8_gram0_left_eq : splitChild? row27031Orientation.signs box27031_8_gram0_run0 0 0 0 10 (-18720785216550) false = box27031_8_gram0_left := by decide +kernel

def box27031_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_run0 0 0 0 10 (-18720785216550) true).map Grid.toRows)
def box27031_8_gram0_right : Option (Grid 12) := box27031_8_gram0_rightRows.map Grid.ofRows
theorem box27031_8_gram0_right_eq : splitChild? row27031Orientation.signs box27031_8_gram0_run0 0 0 0 10 (-18720785216550) true = box27031_8_gram0_right := by decide +kernel

theorem box27031_8_gram1_run : box27031_8_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram0_left

def box27031_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_left 0 0 0 10 (-112916795758729) false).map Grid.toRows)
def box27031_8_gram1_left : Option (Grid 12) := box27031_8_gram1_leftRows.map Grid.ofRows
theorem box27031_8_gram1_left_eq : splitChild? row27031Orientation.signs box27031_8_gram0_left 0 0 0 10 (-112916795758729) false = box27031_8_gram1_left := by decide +kernel

def box27031_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_left 0 0 0 10 (-112916795758729) true).map Grid.toRows)
def box27031_8_gram1_right : Option (Grid 12) := box27031_8_gram1_rightRows.map Grid.ofRows
theorem box27031_8_gram1_right_eq : splitChild? row27031Orientation.signs box27031_8_gram0_left 0 0 0 10 (-112916795758729) true = box27031_8_gram1_right := by decide +kernel

theorem box27031_8_gram2_run : box27031_8_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram1_left

def box27031_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram1_left 0 0 0 7 (114671920349500) false).map Grid.toRows)
def box27031_8_gram2_left : Option (Grid 12) := box27031_8_gram2_leftRows.map Grid.ofRows
theorem box27031_8_gram2_left_eq : splitChild? row27031Orientation.signs box27031_8_gram1_left 0 0 0 7 (114671920349500) false = box27031_8_gram2_left := by decide +kernel

def box27031_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram1_left 0 0 0 7 (114671920349500) true).map Grid.toRows)
def box27031_8_gram2_right : Option (Grid 12) := box27031_8_gram2_rightRows.map Grid.ofRows
theorem box27031_8_gram2_right_eq : splitChild? row27031Orientation.signs box27031_8_gram1_left 0 0 0 7 (114671920349500) true = box27031_8_gram2_right := by decide +kernel

theorem box27031_8_gram123_run : box27031_8_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram1_right

def box27031_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram1_right 0 0 0 7 (114671920349500) false).map Grid.toRows)
def box27031_8_gram123_left : Option (Grid 12) := box27031_8_gram123_leftRows.map Grid.ofRows
theorem box27031_8_gram123_left_eq : splitChild? row27031Orientation.signs box27031_8_gram1_right 0 0 0 7 (114671920349500) false = box27031_8_gram123_left := by decide +kernel

def box27031_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram1_right 0 0 0 7 (114671920349500) true).map Grid.toRows)
def box27031_8_gram123_right : Option (Grid 12) := box27031_8_gram123_rightRows.map Grid.ofRows
theorem box27031_8_gram123_right_eq : splitChild? row27031Orientation.signs box27031_8_gram1_right 0 0 0 7 (114671920349500) true = box27031_8_gram123_right := by decide +kernel

def box27031_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram123_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_8_gram213_run0 : Option (Grid 12) := box27031_8_gram213_run0Rows.map Grid.ofRows
theorem box27031_8_gram213_run0_eq : (box27031_8_gram123_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram213_run0 := by decide +kernel

theorem box27031_8_gram213_run : box27031_8_gram123_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram213_run0 :=
  box27031_8_gram213_run0_eq

def box27031_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram213_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
def box27031_8_gram213_left : Option (Grid 12) := box27031_8_gram213_leftRows.map Grid.ofRows
theorem box27031_8_gram213_left_eq : splitChild? row27031Orientation.signs box27031_8_gram213_run0 0 0 4 7 (-114671920349500) false = box27031_8_gram213_left := by decide +kernel

def box27031_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram213_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
def box27031_8_gram213_right : Option (Grid 12) := box27031_8_gram213_rightRows.map Grid.ofRows
theorem box27031_8_gram213_right_eq : splitChild? row27031Orientation.signs box27031_8_gram213_run0 0 0 4 7 (-114671920349500) true = box27031_8_gram213_right := by decide +kernel

theorem box27031_8_gram356_run : box27031_8_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram0_right

def box27031_8_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_right 0 0 0 10 (75475225325629) false).map Grid.toRows)
def box27031_8_gram356_left : Option (Grid 12) := box27031_8_gram356_leftRows.map Grid.ofRows
theorem box27031_8_gram356_left_eq : splitChild? row27031Orientation.signs box27031_8_gram0_right 0 0 0 10 (75475225325629) false = box27031_8_gram356_left := by decide +kernel

def box27031_8_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram0_right 0 0 0 10 (75475225325629) true).map Grid.toRows)
def box27031_8_gram356_right : Option (Grid 12) := box27031_8_gram356_rightRows.map Grid.ofRows
theorem box27031_8_gram356_right_eq : splitChild? row27031Orientation.signs box27031_8_gram0_right 0 0 0 10 (75475225325629) true = box27031_8_gram356_right := by decide +kernel

theorem box27031_8_gram357_run : box27031_8_gram356_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram356_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram356_left

def box27031_8_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram356_left 0 0 4 7 (-114671920349500) false).map Grid.toRows)
def box27031_8_gram357_left : Option (Grid 12) := box27031_8_gram357_leftRows.map Grid.ofRows
theorem box27031_8_gram357_left_eq : splitChild? row27031Orientation.signs box27031_8_gram356_left 0 0 4 7 (-114671920349500) false = box27031_8_gram357_left := by decide +kernel

def box27031_8_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram356_left 0 0 4 7 (-114671920349500) true).map Grid.toRows)
def box27031_8_gram357_right : Option (Grid 12) := box27031_8_gram357_rightRows.map Grid.ofRows
theorem box27031_8_gram357_right_eq : splitChild? row27031Orientation.signs box27031_8_gram356_left 0 0 4 7 (-114671920349500) true = box27031_8_gram357_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
