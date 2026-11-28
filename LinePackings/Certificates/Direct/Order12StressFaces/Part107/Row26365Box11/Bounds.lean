module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box26365_11_start : Option (Grid 12) := box26365_11_startRows.map Grid.ofRows
theorem box26365_11_start_eq : (some (angleStart row26365Pattern row26365Cuts (207851678114774, 208221114021707))) = box26365_11_start := by decide +kernel

def box26365_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3825261806185316031))).map Grid.toRows)
def box26365_11_gram0_run0 : Option (Grid 12) := box26365_11_gram0_run0Rows.map Grid.ofRows
theorem box26365_11_gram0_run0_eq : (box26365_11_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3825261806185316031)) = box26365_11_gram0_run0 := by decide +kernel

theorem box26365_11_gram0_run : box26365_11_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3825261806185316031) = box26365_11_gram0_run0 :=
  box26365_11_gram0_run0_eq

def box26365_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_run0 0 0 2 9 (-116858542213403) false).map Grid.toRows)
def box26365_11_gram0_left : Option (Grid 12) := box26365_11_gram0_leftRows.map Grid.ofRows
theorem box26365_11_gram0_left_eq : splitChild? row26365Orientation.signs box26365_11_gram0_run0 0 0 2 9 (-116858542213403) false = box26365_11_gram0_left := by decide +kernel

def box26365_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_run0 0 0 2 9 (-116858542213403) true).map Grid.toRows)
def box26365_11_gram0_right : Option (Grid 12) := box26365_11_gram0_rightRows.map Grid.ofRows
theorem box26365_11_gram0_right_eq : splitChild? row26365Orientation.signs box26365_11_gram0_run0 0 0 2 9 (-116858542213403) true = box26365_11_gram0_right := by decide +kernel

theorem box26365_11_gram1_run : box26365_11_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram0_left

def box26365_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_left 0 0 2 4 (-107806747977336) false).map Grid.toRows)
def box26365_11_gram1_left : Option (Grid 12) := box26365_11_gram1_leftRows.map Grid.ofRows
theorem box26365_11_gram1_left_eq : splitChild? row26365Orientation.signs box26365_11_gram0_left 0 0 2 4 (-107806747977336) false = box26365_11_gram1_left := by decide +kernel

def box26365_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram0_left 0 0 2 4 (-107806747977336) true).map Grid.toRows)
def box26365_11_gram1_right : Option (Grid 12) := box26365_11_gram1_rightRows.map Grid.ofRows
theorem box26365_11_gram1_right_eq : splitChild? row26365Orientation.signs box26365_11_gram0_left 0 0 2 4 (-107806747977336) true = box26365_11_gram1_right := by decide +kernel

def box26365_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_11_gram2_run0 : Option (Grid 12) := box26365_11_gram2_run0Rows.map Grid.ofRows
theorem box26365_11_gram2_run0_eq : (box26365_11_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_11_gram2_run0 := by decide +kernel

theorem box26365_11_gram2_run : box26365_11_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_11_gram2_run0 :=
  box26365_11_gram2_run0_eq

def box26365_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_run0 0 0 2 9 (-162539828117555) false).map Grid.toRows)
def box26365_11_gram2_left : Option (Grid 12) := box26365_11_gram2_leftRows.map Grid.ofRows
theorem box26365_11_gram2_left_eq : splitChild? row26365Orientation.signs box26365_11_gram2_run0 0 0 2 9 (-162539828117555) false = box26365_11_gram2_left := by decide +kernel

def box26365_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_run0 0 0 2 9 (-162539828117555) true).map Grid.toRows)
def box26365_11_gram2_right : Option (Grid 12) := box26365_11_gram2_rightRows.map Grid.ofRows
theorem box26365_11_gram2_right_eq : splitChild? row26365Orientation.signs box26365_11_gram2_run0 0 0 2 9 (-162539828117555) true = box26365_11_gram2_right := by decide +kernel

theorem box26365_11_gram3_run : box26365_11_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram2_left

def box26365_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_left 0 0 2 4 (-139985940125674) false).map Grid.toRows)
def box26365_11_gram3_left : Option (Grid 12) := box26365_11_gram3_leftRows.map Grid.ofRows
theorem box26365_11_gram3_left_eq : splitChild? row26365Orientation.signs box26365_11_gram2_left 0 0 2 4 (-139985940125674) false = box26365_11_gram3_left := by decide +kernel

def box26365_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_left 0 0 2 4 (-139985940125674) true).map Grid.toRows)
def box26365_11_gram3_right : Option (Grid 12) := box26365_11_gram3_rightRows.map Grid.ofRows
theorem box26365_11_gram3_right_eq : splitChild? row26365Orientation.signs box26365_11_gram2_left 0 0 2 4 (-139985940125674) true = box26365_11_gram3_right := by decide +kernel

theorem box26365_11_gram5_run : box26365_11_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram3_right

def box26365_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram3_right 0 0 2 9 (-185380471069631) false).map Grid.toRows)
def box26365_11_gram5_left : Option (Grid 12) := box26365_11_gram5_leftRows.map Grid.ofRows
theorem box26365_11_gram5_left_eq : splitChild? row26365Orientation.signs box26365_11_gram3_right 0 0 2 9 (-185380471069631) false = box26365_11_gram5_left := by decide +kernel

def box26365_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram3_right 0 0 2 9 (-185380471069631) true).map Grid.toRows)
def box26365_11_gram5_right : Option (Grid 12) := box26365_11_gram5_rightRows.map Grid.ofRows
theorem box26365_11_gram5_right_eq : splitChild? row26365Orientation.signs box26365_11_gram3_right 0 0 2 9 (-185380471069631) true = box26365_11_gram5_right := by decide +kernel

theorem box26365_11_gram48_run : box26365_11_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram2_right

def box26365_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_right 0 0 2 4 (-139985940125674) false).map Grid.toRows)
def box26365_11_gram48_left : Option (Grid 12) := box26365_11_gram48_leftRows.map Grid.ofRows
theorem box26365_11_gram48_left_eq : splitChild? row26365Orientation.signs box26365_11_gram2_right 0 0 2 4 (-139985940125674) false = box26365_11_gram48_left := by decide +kernel

def box26365_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram2_right 0 0 2 4 (-139985940125674) true).map Grid.toRows)
def box26365_11_gram48_right : Option (Grid 12) := box26365_11_gram48_rightRows.map Grid.ofRows
theorem box26365_11_gram48_right_eq : splitChild? row26365Orientation.signs box26365_11_gram2_right 0 0 2 4 (-139985940125674) true = box26365_11_gram48_right := by decide +kernel

theorem box26365_11_gram50_run : box26365_11_gram48_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram48_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram48_right

def box26365_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram48_right 0 0 2 9 (-139699185165479) false).map Grid.toRows)
def box26365_11_gram50_left : Option (Grid 12) := box26365_11_gram50_leftRows.map Grid.ofRows
theorem box26365_11_gram50_left_eq : splitChild? row26365Orientation.signs box26365_11_gram48_right 0 0 2 9 (-139699185165479) false = box26365_11_gram50_left := by decide +kernel

def box26365_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram48_right 0 0 2 9 (-139699185165479) true).map Grid.toRows)
def box26365_11_gram50_right : Option (Grid 12) := box26365_11_gram50_rightRows.map Grid.ofRows
theorem box26365_11_gram50_right_eq : splitChild? row26365Orientation.signs box26365_11_gram48_right 0 0 2 9 (-139699185165479) true = box26365_11_gram50_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
