module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
def box36653_6_start : Option (Grid 11) := box36653_6_startRows.map Grid.ofRows
theorem box36653_6_start_eq : (some (angleStart row36653Pattern row36653Cuts (196796924326324, 197226789392319))) = box36653_6_start := by decide +kernel

def box36653_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_start.bind (run row36653Orientation.signs 3 0x603254a13260))).map Grid.toRows)
def box36653_6_gram0_run0 : Option (Grid 11) := box36653_6_gram0_run0Rows.map Grid.ofRows
theorem box36653_6_gram0_run0_eq : (box36653_6_start.bind (run row36653Orientation.signs 3 0x603254a13260)) = box36653_6_gram0_run0 := by decide +kernel

theorem box36653_6_gram0_run : box36653_6_start.bind (run row36653Orientation.signs 3 0x603254a13260) = box36653_6_gram0_run0 :=
  box36653_6_gram0_run0_eq

def box36653_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram0_run0 0 0 0 5 (95469058943211) false).map Grid.toRows)
def box36653_6_gram0_left : Option (Grid 11) := box36653_6_gram0_leftRows.map Grid.ofRows
theorem box36653_6_gram0_left_eq : splitChild? row36653Orientation.signs box36653_6_gram0_run0 0 0 0 5 (95469058943211) false = box36653_6_gram0_left := by decide +kernel

def box36653_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram0_run0 0 0 0 5 (95469058943211) true).map Grid.toRows)
def box36653_6_gram0_right : Option (Grid 11) := box36653_6_gram0_rightRows.map Grid.ofRows
theorem box36653_6_gram0_right_eq : splitChild? row36653Orientation.signs box36653_6_gram0_run0 0 0 0 5 (95469058943211) true = box36653_6_gram0_right := by decide +kernel

def box36653_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram0_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
def box36653_6_gram1_run0 : Option (Grid 11) := box36653_6_gram1_run0Rows.map Grid.ofRows
theorem box36653_6_gram1_run0_eq : (box36653_6_gram0_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_6_gram1_run0 := by decide +kernel

theorem box36653_6_gram1_run : box36653_6_gram0_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_6_gram1_run0 :=
  box36653_6_gram1_run0_eq

def box36653_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_run0 0 0 0 8 (95469058943211) false).map Grid.toRows)
def box36653_6_gram1_left : Option (Grid 11) := box36653_6_gram1_leftRows.map Grid.ofRows
theorem box36653_6_gram1_left_eq : splitChild? row36653Orientation.signs box36653_6_gram1_run0 0 0 0 8 (95469058943211) false = box36653_6_gram1_left := by decide +kernel

def box36653_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_run0 0 0 0 8 (95469058943211) true).map Grid.toRows)
def box36653_6_gram1_right : Option (Grid 11) := box36653_6_gram1_rightRows.map Grid.ofRows
theorem box36653_6_gram1_right_eq : splitChild? row36653Orientation.signs box36653_6_gram1_run0 0 0 0 8 (95469058943211) true = box36653_6_gram1_right := by decide +kernel

def box36653_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_6_gram124_run0 : Option (Grid 11) := box36653_6_gram124_run0Rows.map Grid.ofRows
theorem box36653_6_gram124_run0_eq : (box36653_6_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_6_gram124_run0 := by decide +kernel

theorem box36653_6_gram124_run : box36653_6_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_6_gram124_run0 :=
  box36653_6_gram124_run0_eq

def box36653_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_run0 0 0 0 8 (95469058943211) false).map Grid.toRows)
def box36653_6_gram124_left : Option (Grid 11) := box36653_6_gram124_leftRows.map Grid.ofRows
theorem box36653_6_gram124_left_eq : splitChild? row36653Orientation.signs box36653_6_gram124_run0 0 0 0 8 (95469058943211) false = box36653_6_gram124_left := by decide +kernel

def box36653_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_run0 0 0 0 8 (95469058943211) true).map Grid.toRows)
def box36653_6_gram124_right : Option (Grid 11) := box36653_6_gram124_rightRows.map Grid.ofRows
theorem box36653_6_gram124_right_eq : splitChild? row36653Orientation.signs box36653_6_gram124_run0 0 0 0 8 (95469058943211) true = box36653_6_gram124_right := by decide +kernel

theorem box36653_6_gram125_run : box36653_6_gram124_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram124_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram124_left

def box36653_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_left 0 0 5 8 (-95469058943212) false).map Grid.toRows)
def box36653_6_gram125_left : Option (Grid 11) := box36653_6_gram125_leftRows.map Grid.ofRows
theorem box36653_6_gram125_left_eq : splitChild? row36653Orientation.signs box36653_6_gram124_left 0 0 5 8 (-95469058943212) false = box36653_6_gram125_left := by decide +kernel

def box36653_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_left 0 0 5 8 (-95469058943212) true).map Grid.toRows)
def box36653_6_gram125_right : Option (Grid 11) := box36653_6_gram125_rightRows.map Grid.ofRows
theorem box36653_6_gram125_right_eq : splitChild? row36653Orientation.signs box36653_6_gram124_left 0 0 5 8 (-95469058943212) true = box36653_6_gram125_right := by decide +kernel

theorem box36653_6_gram126_run : box36653_6_gram125_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram125_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram125_left

def box36653_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram125_left 0 0 0 5 (146347924167765) false).map Grid.toRows)
def box36653_6_gram126_left : Option (Grid 11) := box36653_6_gram126_leftRows.map Grid.ofRows
theorem box36653_6_gram126_left_eq : splitChild? row36653Orientation.signs box36653_6_gram125_left 0 0 0 5 (146347924167765) false = box36653_6_gram126_left := by decide +kernel

def box36653_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram125_left 0 0 0 5 (146347924167765) true).map Grid.toRows)
def box36653_6_gram126_right : Option (Grid 11) := box36653_6_gram126_rightRows.map Grid.ofRows
theorem box36653_6_gram126_right_eq : splitChild? row36653Orientation.signs box36653_6_gram125_left 0 0 0 5 (146347924167765) true = box36653_6_gram126_right := by decide +kernel

theorem box36653_6_gram160_run : box36653_6_gram126_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram126_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram126_right

def box36653_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram126_right 0 0 0 8 (44590193718657) false).map Grid.toRows)
def box36653_6_gram160_left : Option (Grid 11) := box36653_6_gram160_leftRows.map Grid.ofRows
theorem box36653_6_gram160_left_eq : splitChild? row36653Orientation.signs box36653_6_gram126_right 0 0 0 8 (44590193718657) false = box36653_6_gram160_left := by decide +kernel

def box36653_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram126_right 0 0 0 8 (44590193718657) true).map Grid.toRows)
def box36653_6_gram160_right : Option (Grid 11) := box36653_6_gram160_rightRows.map Grid.ofRows
theorem box36653_6_gram160_right_eq : splitChild? row36653Orientation.signs box36653_6_gram126_right 0 0 0 8 (44590193718657) true = box36653_6_gram160_right := by decide +kernel

theorem box36653_6_gram223_run : box36653_6_gram125_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram125_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram125_right

def box36653_6_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram125_right 0 0 0 5 (146347924167765) false).map Grid.toRows)
def box36653_6_gram223_left : Option (Grid 11) := box36653_6_gram223_leftRows.map Grid.ofRows
theorem box36653_6_gram223_left_eq : splitChild? row36653Orientation.signs box36653_6_gram125_right 0 0 0 5 (146347924167765) false = box36653_6_gram223_left := by decide +kernel

def box36653_6_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram125_right 0 0 0 5 (146347924167765) true).map Grid.toRows)
def box36653_6_gram223_right : Option (Grid 11) := box36653_6_gram223_rightRows.map Grid.ofRows
theorem box36653_6_gram223_right_eq : splitChild? row36653Orientation.signs box36653_6_gram125_right 0 0 0 5 (146347924167765) true = box36653_6_gram223_right := by decide +kernel

theorem box36653_6_gram292_run : box36653_6_gram124_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram124_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram124_right

def box36653_6_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_right 0 0 5 8 (-95469058943212) false).map Grid.toRows)
def box36653_6_gram292_left : Option (Grid 11) := box36653_6_gram292_leftRows.map Grid.ofRows
theorem box36653_6_gram292_left_eq : splitChild? row36653Orientation.signs box36653_6_gram124_right 0 0 5 8 (-95469058943212) false = box36653_6_gram292_left := by decide +kernel

def box36653_6_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram124_right 0 0 5 8 (-95469058943212) true).map Grid.toRows)
def box36653_6_gram292_right : Option (Grid 11) := box36653_6_gram292_rightRows.map Grid.ofRows
theorem box36653_6_gram292_right_eq : splitChild? row36653Orientation.signs box36653_6_gram124_right 0 0 5 8 (-95469058943212) true = box36653_6_gram292_right := by decide +kernel

theorem box36653_6_gram354_run : box36653_6_gram292_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram292_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram292_right

def box36653_6_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram292_right 0 0 0 5 (146347924167765) false).map Grid.toRows)
def box36653_6_gram354_left : Option (Grid 11) := box36653_6_gram354_leftRows.map Grid.ofRows
theorem box36653_6_gram354_left_eq : splitChild? row36653Orientation.signs box36653_6_gram292_right 0 0 0 5 (146347924167765) false = box36653_6_gram354_left := by decide +kernel

def box36653_6_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram292_right 0 0 0 5 (146347924167765) true).map Grid.toRows)
def box36653_6_gram354_right : Option (Grid 11) := box36653_6_gram354_rightRows.map Grid.ofRows
theorem box36653_6_gram354_right_eq : splitChild? row36653Orientation.signs box36653_6_gram292_right 0 0 0 5 (146347924167765) true = box36653_6_gram354_right := by decide +kernel

theorem box36653_6_gram398_run : box36653_6_gram354_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram354_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram354_right

def box36653_6_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram354_right 0 0 0 8 (146347924167765) false).map Grid.toRows)
def box36653_6_gram398_left : Option (Grid 11) := box36653_6_gram398_leftRows.map Grid.ofRows
theorem box36653_6_gram398_left_eq : splitChild? row36653Orientation.signs box36653_6_gram354_right 0 0 0 8 (146347924167765) false = box36653_6_gram398_left := by decide +kernel

def box36653_6_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram354_right 0 0 0 8 (146347924167765) true).map Grid.toRows)
def box36653_6_gram398_right : Option (Grid 11) := box36653_6_gram398_rightRows.map Grid.ofRows
theorem box36653_6_gram398_right_eq : splitChild? row36653Orientation.signs box36653_6_gram354_right 0 0 0 8 (146347924167765) true = box36653_6_gram398_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
