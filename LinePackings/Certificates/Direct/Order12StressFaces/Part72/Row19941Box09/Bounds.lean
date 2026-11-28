module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (205450344719711, 205635062673177)))).map Grid.toRows)
def box19941_9_start : Option (Grid 12) := box19941_9_startRows.map Grid.ofRows
theorem box19941_9_start_eq : (some (angleStart row19941Pattern row19941Cuts (205450344719711, 205635062673177))) = box19941_9_start := by decide +kernel

def box19941_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_start.bind (run row19941Orientation.signs 11 0x21303210215321303210215321303210753121303210))).map Grid.toRows)
def box19941_9_gram0_run0 : Option (Grid 12) := box19941_9_gram0_run0Rows.map Grid.ofRows
theorem box19941_9_gram0_run0_eq : (box19941_9_start.bind (run row19941Orientation.signs 11 0x21303210215321303210215321303210753121303210)) = box19941_9_gram0_run0 := by decide +kernel

theorem box19941_9_gram0_run : box19941_9_start.bind (run row19941Orientation.signs 11 0x21303210215321303210215321303210753121303210) = box19941_9_gram0_run0 :=
  box19941_9_gram0_run0_eq

def box19941_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram0_run0 0 0 1 11 (112039533656830) false).map Grid.toRows)
def box19941_9_gram0_left : Option (Grid 12) := box19941_9_gram0_leftRows.map Grid.ofRows
theorem box19941_9_gram0_left_eq : splitChild? row19941Orientation.signs box19941_9_gram0_run0 0 0 1 11 (112039533656830) false = box19941_9_gram0_left := by decide +kernel

def box19941_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram0_run0 0 0 1 11 (112039533656830) true).map Grid.toRows)
def box19941_9_gram0_right : Option (Grid 12) := box19941_9_gram0_rightRows.map Grid.ofRows
theorem box19941_9_gram0_right_eq : splitChild? row19941Orientation.signs box19941_9_gram0_run0 0 0 1 11 (112039533656830) true = box19941_9_gram0_right := by decide +kernel

def box19941_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421060526032502182302130321072536153215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_9_gram1_run0 : Option (Grid 12) := box19941_9_gram1_run0Rows.map Grid.ofRows
theorem box19941_9_gram1_run0_eq : (box19941_9_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421060526032502182302130321072536153215321303210215321303210215321303210215321303210)) = box19941_9_gram1_run0 := by decide +kernel

theorem box19941_9_gram1_run : box19941_9_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421060526032502182302130321072536153215321303210215321303210215321303210215321303210) = box19941_9_gram1_run0 :=
  box19941_9_gram1_run0_eq

def box19941_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram1_run0 0 0 3 11 (-112039533656831) false).map Grid.toRows)
def box19941_9_gram1_left : Option (Grid 12) := box19941_9_gram1_leftRows.map Grid.ofRows
theorem box19941_9_gram1_left_eq : splitChild? row19941Orientation.signs box19941_9_gram1_run0 0 0 3 11 (-112039533656831) false = box19941_9_gram1_left := by decide +kernel

def box19941_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram1_run0 0 0 3 11 (-112039533656831) true).map Grid.toRows)
def box19941_9_gram1_right : Option (Grid 12) := box19941_9_gram1_rightRows.map Grid.ofRows
theorem box19941_9_gram1_right_eq : splitChild? row19941Orientation.signs box19941_9_gram1_run0 0 0 3 11 (-112039533656831) true = box19941_9_gram1_right := by decide +kernel

theorem box19941_9_gram2_run : box19941_9_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram1_left

def box19941_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram1_left 0 0 4 11 (112039533656830) false).map Grid.toRows)
def box19941_9_gram2_left : Option (Grid 12) := box19941_9_gram2_leftRows.map Grid.ofRows
theorem box19941_9_gram2_left_eq : splitChild? row19941Orientation.signs box19941_9_gram1_left 0 0 4 11 (112039533656830) false = box19941_9_gram2_left := by decide +kernel

def box19941_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram1_left 0 0 4 11 (112039533656830) true).map Grid.toRows)
def box19941_9_gram2_right : Option (Grid 12) := box19941_9_gram2_rightRows.map Grid.ofRows
theorem box19941_9_gram2_right_eq : splitChild? row19941Orientation.signs box19941_9_gram1_left 0 0 4 11 (112039533656830) true = box19941_9_gram2_right := by decide +kernel

theorem box19941_9_gram3_run : box19941_9_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram2_left

def box19941_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram2_left 0 0 1 11 (65241769148657) false).map Grid.toRows)
def box19941_9_gram3_left : Option (Grid 12) := box19941_9_gram3_leftRows.map Grid.ofRows
theorem box19941_9_gram3_left_eq : splitChild? row19941Orientation.signs box19941_9_gram2_left 0 0 1 11 (65241769148657) false = box19941_9_gram3_left := by decide +kernel

def box19941_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram2_left 0 0 1 11 (65241769148657) true).map Grid.toRows)
def box19941_9_gram3_right : Option (Grid 12) := box19941_9_gram3_rightRows.map Grid.ofRows
theorem box19941_9_gram3_right_eq : splitChild? row19941Orientation.signs box19941_9_gram2_left 0 0 1 11 (65241769148657) true = box19941_9_gram3_right := by decide +kernel

theorem box19941_9_gram4_run : box19941_9_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram3_left

def box19941_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram3_left 0 0 3 11 (-158837298165004) false).map Grid.toRows)
def box19941_9_gram4_left : Option (Grid 12) := box19941_9_gram4_leftRows.map Grid.ofRows
theorem box19941_9_gram4_left_eq : splitChild? row19941Orientation.signs box19941_9_gram3_left 0 0 3 11 (-158837298165004) false = box19941_9_gram4_left := by decide +kernel

def box19941_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram3_left 0 0 3 11 (-158837298165004) true).map Grid.toRows)
def box19941_9_gram4_right : Option (Grid 12) := box19941_9_gram4_rightRows.map Grid.ofRows
theorem box19941_9_gram4_right_eq : splitChild? row19941Orientation.signs box19941_9_gram3_left 0 0 3 11 (-158837298165004) true = box19941_9_gram4_right := by decide +kernel

theorem box19941_9_gram18_run : box19941_9_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram4_right

def box19941_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram4_right 0 0 4 11 (65241769148657) false).map Grid.toRows)
def box19941_9_gram18_left : Option (Grid 12) := box19941_9_gram18_leftRows.map Grid.ofRows
theorem box19941_9_gram18_left_eq : splitChild? row19941Orientation.signs box19941_9_gram4_right 0 0 4 11 (65241769148657) false = box19941_9_gram18_left := by decide +kernel

def box19941_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram4_right 0 0 4 11 (65241769148657) true).map Grid.toRows)
def box19941_9_gram18_right : Option (Grid 12) := box19941_9_gram18_rightRows.map Grid.ofRows
theorem box19941_9_gram18_right_eq : splitChild? row19941Orientation.signs box19941_9_gram4_right 0 0 4 11 (65241769148657) true = box19941_9_gram18_right := by decide +kernel

theorem box19941_9_gram19_run : box19941_9_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram18_left

def box19941_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram18_left 0 0 1 11 (41842886894570) false).map Grid.toRows)
def box19941_9_gram19_left : Option (Grid 12) := box19941_9_gram19_leftRows.map Grid.ofRows
theorem box19941_9_gram19_left_eq : splitChild? row19941Orientation.signs box19941_9_gram18_left 0 0 1 11 (41842886894570) false = box19941_9_gram19_left := by decide +kernel

def box19941_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram18_left 0 0 1 11 (41842886894570) true).map Grid.toRows)
def box19941_9_gram19_right : Option (Grid 12) := box19941_9_gram19_rightRows.map Grid.ofRows
theorem box19941_9_gram19_right_eq : splitChild? row19941Orientation.signs box19941_9_gram18_left 0 0 1 11 (41842886894570) true = box19941_9_gram19_right := by decide +kernel

def box19941_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_9_gram83_run0 : Option (Grid 12) := box19941_9_gram83_run0Rows.map Grid.ofRows
theorem box19941_9_gram83_run0_eq : (box19941_9_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_9_gram83_run0 := by decide +kernel

theorem box19941_9_gram83_run : box19941_9_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_9_gram83_run0 :=
  box19941_9_gram83_run0_eq

def box19941_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram83_run0 0 0 4 11 (65241769148657) false).map Grid.toRows)
def box19941_9_gram83_left : Option (Grid 12) := box19941_9_gram83_leftRows.map Grid.ofRows
theorem box19941_9_gram83_left_eq : splitChild? row19941Orientation.signs box19941_9_gram83_run0 0 0 4 11 (65241769148657) false = box19941_9_gram83_left := by decide +kernel

def box19941_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram83_run0 0 0 4 11 (65241769148657) true).map Grid.toRows)
def box19941_9_gram83_right : Option (Grid 12) := box19941_9_gram83_rightRows.map Grid.ofRows
theorem box19941_9_gram83_right_eq : splitChild? row19941Orientation.signs box19941_9_gram83_run0 0 0 4 11 (65241769148657) true = box19941_9_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
