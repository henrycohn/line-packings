module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30129_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30129Pattern row30129Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30129_5_start : Option (Grid 12) := box30129_5_startRows.map Grid.ofRows
theorem box30129_5_start_eq : (some (angleStart row30129Pattern row30129Cuts (205635062673177, 206004498580110))) = box30129_5_start := by decide +kernel

def box30129_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_start.bind (run row30129Orientation.signs 3 0x85ba82b565b2))).map Grid.toRows)
def box30129_5_gram0_run0 : Option (Grid 12) := box30129_5_gram0_run0Rows.map Grid.ofRows
theorem box30129_5_gram0_run0_eq : (box30129_5_start.bind (run row30129Orientation.signs 3 0x85ba82b565b2)) = box30129_5_gram0_run0 := by decide +kernel

theorem box30129_5_gram0_run : box30129_5_start.bind (run row30129Orientation.signs 3 0x85ba82b565b2) = box30129_5_gram0_run0 :=
  box30129_5_gram0_run0_eq

def box30129_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_run0 0 0 2 8 (-55545836594040) false).map Grid.toRows)
def box30129_5_gram0_left : Option (Grid 12) := box30129_5_gram0_leftRows.map Grid.ofRows
theorem box30129_5_gram0_left_eq : splitChild? row30129Orientation.signs box30129_5_gram0_run0 0 0 2 8 (-55545836594040) false = box30129_5_gram0_left := by decide +kernel

def box30129_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_run0 0 0 2 8 (-55545836594040) true).map Grid.toRows)
def box30129_5_gram0_right : Option (Grid 12) := box30129_5_gram0_rightRows.map Grid.ofRows
theorem box30129_5_gram0_right_eq : splitChild? row30129Orientation.signs box30129_5_gram0_run0 0 0 2 8 (-55545836594040) true = box30129_5_gram0_right := by decide +kernel

theorem box30129_5_gram1_run : box30129_5_gram0_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram0_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram0_left

def box30129_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_left 0 0 4 5 (114756288986714) false).map Grid.toRows)
def box30129_5_gram1_left : Option (Grid 12) := box30129_5_gram1_leftRows.map Grid.ofRows
theorem box30129_5_gram1_left_eq : splitChild? row30129Orientation.signs box30129_5_gram0_left 0 0 4 5 (114756288986714) false = box30129_5_gram1_left := by decide +kernel

def box30129_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_left 0 0 4 5 (114756288986714) true).map Grid.toRows)
def box30129_5_gram1_right : Option (Grid 12) := box30129_5_gram1_rightRows.map Grid.ofRows
theorem box30129_5_gram1_right_eq : splitChild? row30129Orientation.signs box30129_5_gram0_left 0 0 4 5 (114756288986714) true = box30129_5_gram1_right := by decide +kernel

def box30129_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram1_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
def box30129_5_gram2_run0 : Option (Grid 12) := box30129_5_gram2_run0Rows.map Grid.ofRows
theorem box30129_5_gram2_run0_eq : (box30129_5_gram1_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_5_gram2_run0 := by decide +kernel

theorem box30129_5_gram2_run : box30129_5_gram1_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_5_gram2_run0 :=
  box30129_5_gram2_run0_eq

def box30129_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_run0 0 0 2 8 (-130775167587075) false).map Grid.toRows)
def box30129_5_gram2_left : Option (Grid 12) := box30129_5_gram2_leftRows.map Grid.ofRows
theorem box30129_5_gram2_left_eq : splitChild? row30129Orientation.signs box30129_5_gram2_run0 0 0 2 8 (-130775167587075) false = box30129_5_gram2_left := by decide +kernel

def box30129_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_run0 0 0 2 8 (-130775167587075) true).map Grid.toRows)
def box30129_5_gram2_right : Option (Grid 12) := box30129_5_gram2_rightRows.map Grid.ofRows
theorem box30129_5_gram2_right_eq : splitChild? row30129Orientation.signs box30129_5_gram2_run0 0 0 2 8 (-130775167587075) true = box30129_5_gram2_right := by decide +kernel

theorem box30129_5_gram3_run : box30129_5_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram2_left

def box30129_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_left 0 0 5 8 (-81660115695471) false).map Grid.toRows)
def box30129_5_gram3_left : Option (Grid 12) := box30129_5_gram3_leftRows.map Grid.ofRows
theorem box30129_5_gram3_left_eq : splitChild? row30129Orientation.signs box30129_5_gram2_left 0 0 5 8 (-81660115695471) false = box30129_5_gram3_left := by decide +kernel

def box30129_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_left 0 0 5 8 (-81660115695471) true).map Grid.toRows)
def box30129_5_gram3_right : Option (Grid 12) := box30129_5_gram3_rightRows.map Grid.ofRows
theorem box30129_5_gram3_right_eq : splitChild? row30129Orientation.signs box30129_5_gram2_left 0 0 5 8 (-81660115695471) true = box30129_5_gram3_right := by decide +kernel

theorem box30129_5_gram4_run : box30129_5_gram3_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram3_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram3_left

def box30129_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram3_left 0 0 4 5 (69132184190016) false).map Grid.toRows)
def box30129_5_gram4_left : Option (Grid 12) := box30129_5_gram4_leftRows.map Grid.ofRows
theorem box30129_5_gram4_left_eq : splitChild? row30129Orientation.signs box30129_5_gram3_left 0 0 4 5 (69132184190016) false = box30129_5_gram4_left := by decide +kernel

def box30129_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram3_left 0 0 4 5 (69132184190016) true).map Grid.toRows)
def box30129_5_gram4_right : Option (Grid 12) := box30129_5_gram4_rightRows.map Grid.ofRows
theorem box30129_5_gram4_right_eq : splitChild? row30129Orientation.signs box30129_5_gram3_left 0 0 4 5 (69132184190016) true = box30129_5_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
