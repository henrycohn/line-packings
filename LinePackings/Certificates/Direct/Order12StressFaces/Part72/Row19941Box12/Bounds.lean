module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206004498580110, 206189216533576)))).map Grid.toRows)
def box19941_12_start : Option (Grid 12) := box19941_12_startRows.map Grid.ofRows
theorem box19941_12_start_eq : (some (angleStart row19941Pattern row19941Cuts (206004498580110, 206189216533576))) = box19941_12_start := by decide +kernel

def box19941_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_start.bind (run row19941Orientation.signs 19 0x21303210215332102153213032102153213032102153213032102153b6523251753121303210))).map Grid.toRows)
def box19941_12_gram0_run0 : Option (Grid 12) := box19941_12_gram0_run0Rows.map Grid.ofRows
theorem box19941_12_gram0_run0_eq : (box19941_12_start.bind (run row19941Orientation.signs 19 0x21303210215332102153213032102153213032102153213032102153b6523251753121303210)) = box19941_12_gram0_run0 := by decide +kernel

theorem box19941_12_gram0_run : box19941_12_start.bind (run row19941Orientation.signs 19 0x21303210215332102153213032102153213032102153213032102153b6523251753121303210) = box19941_12_gram0_run0 :=
  box19941_12_gram0_run0_eq

def box19941_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram0_run0 0 0 1 11 (113126662309777) false).map Grid.toRows)
def box19941_12_gram0_left : Option (Grid 12) := box19941_12_gram0_leftRows.map Grid.ofRows
theorem box19941_12_gram0_left_eq : splitChild? row19941Orientation.signs box19941_12_gram0_run0 0 0 1 11 (113126662309777) false = box19941_12_gram0_left := by decide +kernel

def box19941_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram0_run0 0 0 1 11 (113126662309777) true).map Grid.toRows)
def box19941_12_gram0_right : Option (Grid 12) := box19941_12_gram0_rightRows.map Grid.ofRows
theorem box19941_12_gram0_right_eq : splitChild? row19941Orientation.signs box19941_12_gram0_run0 0 0 1 11 (113126662309777) true = box19941_12_gram0_right := by decide +kernel

def box19941_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram0_left.bind (run row19941Orientation.signs 24 0x657163208230213061204210321072536153215360526032502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_12_gram1_run0 : Option (Grid 12) := box19941_12_gram1_run0Rows.map Grid.ofRows
theorem box19941_12_gram1_run0_eq : (box19941_12_gram0_left.bind (run row19941Orientation.signs 24 0x657163208230213061204210321072536153215360526032502121303210215321303210215321303210215321303210)) = box19941_12_gram1_run0 := by decide +kernel

theorem box19941_12_gram1_run : box19941_12_gram0_left.bind (run row19941Orientation.signs 24 0x657163208230213061204210321072536153215360526032502121303210215321303210215321303210215321303210) = box19941_12_gram1_run0 :=
  box19941_12_gram1_run0_eq

def box19941_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram1_run0 0 0 3 11 (-113126662309777) false).map Grid.toRows)
def box19941_12_gram1_left : Option (Grid 12) := box19941_12_gram1_leftRows.map Grid.ofRows
theorem box19941_12_gram1_left_eq : splitChild? row19941Orientation.signs box19941_12_gram1_run0 0 0 3 11 (-113126662309777) false = box19941_12_gram1_left := by decide +kernel

def box19941_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram1_run0 0 0 3 11 (-113126662309777) true).map Grid.toRows)
def box19941_12_gram1_right : Option (Grid 12) := box19941_12_gram1_rightRows.map Grid.ofRows
theorem box19941_12_gram1_right_eq : splitChild? row19941Orientation.signs box19941_12_gram1_run0 0 0 3 11 (-113126662309777) true = box19941_12_gram1_right := by decide +kernel

def box19941_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_12_gram2_run0 : Option (Grid 12) := box19941_12_gram2_run0Rows.map Grid.ofRows
theorem box19941_12_gram2_run0_eq : (box19941_12_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_12_gram2_run0 := by decide +kernel

theorem box19941_12_gram2_run : box19941_12_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_12_gram2_run0 :=
  box19941_12_gram2_run0_eq

def box19941_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_run0 0 0 4 11 (113126662309777) false).map Grid.toRows)
def box19941_12_gram2_left : Option (Grid 12) := box19941_12_gram2_leftRows.map Grid.ofRows
theorem box19941_12_gram2_left_eq : splitChild? row19941Orientation.signs box19941_12_gram2_run0 0 0 4 11 (113126662309777) false = box19941_12_gram2_left := by decide +kernel

def box19941_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_run0 0 0 4 11 (113126662309777) true).map Grid.toRows)
def box19941_12_gram2_right : Option (Grid 12) := box19941_12_gram2_rightRows.map Grid.ofRows
theorem box19941_12_gram2_right_eq : splitChild? row19941Orientation.signs box19941_12_gram2_run0 0 0 4 11 (113126662309777) true = box19941_12_gram2_right := by decide +kernel

theorem box19941_12_gram3_run : box19941_12_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram2_left

def box19941_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_left 0 0 1 11 (66595385197877) false).map Grid.toRows)
def box19941_12_gram3_left : Option (Grid 12) := box19941_12_gram3_leftRows.map Grid.ofRows
theorem box19941_12_gram3_left_eq : splitChild? row19941Orientation.signs box19941_12_gram2_left 0 0 1 11 (66595385197877) false = box19941_12_gram3_left := by decide +kernel

def box19941_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram2_left 0 0 1 11 (66595385197877) true).map Grid.toRows)
def box19941_12_gram3_right : Option (Grid 12) := box19941_12_gram3_rightRows.map Grid.ofRows
theorem box19941_12_gram3_right_eq : splitChild? row19941Orientation.signs box19941_12_gram2_left 0 0 1 11 (66595385197877) true = box19941_12_gram3_right := by decide +kernel

def box19941_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram3_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_12_gram4_run0 : Option (Grid 12) := box19941_12_gram4_run0Rows.map Grid.ofRows
theorem box19941_12_gram4_run0_eq : (box19941_12_gram3_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_12_gram4_run0 := by decide +kernel

theorem box19941_12_gram4_run : box19941_12_gram3_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_12_gram4_run0 :=
  box19941_12_gram4_run0_eq

def box19941_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram4_run0 0 0 3 11 (-159657939421677) false).map Grid.toRows)
def box19941_12_gram4_left : Option (Grid 12) := box19941_12_gram4_leftRows.map Grid.ofRows
theorem box19941_12_gram4_left_eq : splitChild? row19941Orientation.signs box19941_12_gram4_run0 0 0 3 11 (-159657939421677) false = box19941_12_gram4_left := by decide +kernel

def box19941_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram4_run0 0 0 3 11 (-159657939421677) true).map Grid.toRows)
def box19941_12_gram4_right : Option (Grid 12) := box19941_12_gram4_rightRows.map Grid.ofRows
theorem box19941_12_gram4_right_eq : splitChild? row19941Orientation.signs box19941_12_gram4_run0 0 0 3 11 (-159657939421677) true = box19941_12_gram4_right := by decide +kernel

theorem box19941_12_gram18_run : box19941_12_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram4_right

def box19941_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram4_right 0 0 4 11 (66595385197877) false).map Grid.toRows)
def box19941_12_gram18_left : Option (Grid 12) := box19941_12_gram18_leftRows.map Grid.ofRows
theorem box19941_12_gram18_left_eq : splitChild? row19941Orientation.signs box19941_12_gram4_right 0 0 4 11 (66595385197877) false = box19941_12_gram18_left := by decide +kernel

def box19941_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram4_right 0 0 4 11 (66595385197877) true).map Grid.toRows)
def box19941_12_gram18_right : Option (Grid 12) := box19941_12_gram18_rightRows.map Grid.ofRows
theorem box19941_12_gram18_right_eq : splitChild? row19941Orientation.signs box19941_12_gram4_right 0 0 4 11 (66595385197877) true = box19941_12_gram18_right := by decide +kernel

theorem box19941_12_gram19_run : box19941_12_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram18_left

def box19941_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram18_left 0 0 3 11 (-136392300865727) false).map Grid.toRows)
def box19941_12_gram19_left : Option (Grid 12) := box19941_12_gram19_leftRows.map Grid.ofRows
theorem box19941_12_gram19_left_eq : splitChild? row19941Orientation.signs box19941_12_gram18_left 0 0 3 11 (-136392300865727) false = box19941_12_gram19_left := by decide +kernel

def box19941_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram18_left 0 0 3 11 (-136392300865727) true).map Grid.toRows)
def box19941_12_gram19_right : Option (Grid 12) := box19941_12_gram19_rightRows.map Grid.ofRows
theorem box19941_12_gram19_right_eq : splitChild? row19941Orientation.signs box19941_12_gram18_left 0 0 3 11 (-136392300865727) true = box19941_12_gram19_right := by decide +kernel

def box19941_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_12_gram109_run0 : Option (Grid 12) := box19941_12_gram109_run0Rows.map Grid.ofRows
theorem box19941_12_gram109_run0_eq : (box19941_12_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_12_gram109_run0 := by decide +kernel

theorem box19941_12_gram109_run : box19941_12_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_12_gram109_run0 :=
  box19941_12_gram109_run0_eq

def box19941_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram109_run0 0 0 4 11 (66595385197877) false).map Grid.toRows)
def box19941_12_gram109_left : Option (Grid 12) := box19941_12_gram109_leftRows.map Grid.ofRows
theorem box19941_12_gram109_left_eq : splitChild? row19941Orientation.signs box19941_12_gram109_run0 0 0 4 11 (66595385197877) false = box19941_12_gram109_left := by decide +kernel

def box19941_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram109_run0 0 0 4 11 (66595385197877) true).map Grid.toRows)
def box19941_12_gram109_right : Option (Grid 12) := box19941_12_gram109_rightRows.map Grid.ofRows
theorem box19941_12_gram109_right_eq : splitChild? row19941Orientation.signs box19941_12_gram109_run0 0 0 4 11 (66595385197877) true = box19941_12_gram109_right := by decide +kernel

theorem box19941_12_gram110_run : box19941_12_gram109_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram109_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram109_left

def box19941_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram109_left 0 0 3 11 (-138910317425640) false).map Grid.toRows)
def box19941_12_gram110_left : Option (Grid 12) := box19941_12_gram110_leftRows.map Grid.ofRows
theorem box19941_12_gram110_left_eq : splitChild? row19941Orientation.signs box19941_12_gram109_left 0 0 3 11 (-138910317425640) false = box19941_12_gram110_left := by decide +kernel

def box19941_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram109_left 0 0 3 11 (-138910317425640) true).map Grid.toRows)
def box19941_12_gram110_right : Option (Grid 12) := box19941_12_gram110_rightRows.map Grid.ofRows
theorem box19941_12_gram110_right_eq : splitChild? row19941Orientation.signs box19941_12_gram109_left 0 0 3 11 (-138910317425640) true = box19941_12_gram110_right := by decide +kernel

theorem box19941_12_gram112_run : box19941_12_gram110_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram110_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram110_right

def box19941_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram110_right 0 0 1 11 (89861023753827) false).map Grid.toRows)
def box19941_12_gram112_left : Option (Grid 12) := box19941_12_gram112_leftRows.map Grid.ofRows
theorem box19941_12_gram112_left_eq : splitChild? row19941Orientation.signs box19941_12_gram110_right 0 0 1 11 (89861023753827) false = box19941_12_gram112_left := by decide +kernel

def box19941_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram110_right 0 0 1 11 (89861023753827) true).map Grid.toRows)
def box19941_12_gram112_right : Option (Grid 12) := box19941_12_gram112_rightRows.map Grid.ofRows
theorem box19941_12_gram112_right_eq : splitChild? row19941Orientation.signs box19941_12_gram110_right 0 0 1 11 (89861023753827) true = box19941_12_gram112_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
