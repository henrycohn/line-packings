module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30373_13_start : Option (Grid 12) := box30373_13_startRows.map Grid.ofRows
theorem box30373_13_start_eq : (some (angleStart row30373Pattern row30373Cuts (208590549928640, 208959985835573))) = box30373_13_start := by decide +kernel

def box30373_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
def box30373_13_gram0_run0 : Option (Grid 12) := box30373_13_gram0_run0Rows.map Grid.ofRows
theorem box30373_13_gram0_run0_eq : (box30373_13_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_13_gram0_run0 := by decide +kernel

theorem box30373_13_gram0_run : box30373_13_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_13_gram0_run0 :=
  box30373_13_gram0_run0_eq

def box30373_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram0_run0 0 0 0 9 (128340674633720) false).map Grid.toRows)
def box30373_13_gram0_left : Option (Grid 12) := box30373_13_gram0_leftRows.map Grid.ofRows
theorem box30373_13_gram0_left_eq : splitChild? row30373Orientation.signs box30373_13_gram0_run0 0 0 0 9 (128340674633720) false = box30373_13_gram0_left := by decide +kernel

def box30373_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram0_run0 0 0 0 9 (128340674633720) true).map Grid.toRows)
def box30373_13_gram0_right : Option (Grid 12) := box30373_13_gram0_rightRows.map Grid.ofRows
theorem box30373_13_gram0_right_eq : splitChild? row30373Orientation.signs box30373_13_gram0_run0 0 0 0 9 (128340674633720) true = box30373_13_gram0_right := by decide +kernel

theorem box30373_13_gram18_run : box30373_13_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_13_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_13_gram0_right

def box30373_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram0_right 0 0 0 5 (102846037786103) false).map Grid.toRows)
def box30373_13_gram18_left : Option (Grid 12) := box30373_13_gram18_leftRows.map Grid.ofRows
theorem box30373_13_gram18_left_eq : splitChild? row30373Orientation.signs box30373_13_gram0_right 0 0 0 5 (102846037786103) false = box30373_13_gram18_left := by decide +kernel

def box30373_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram0_right 0 0 0 5 (102846037786103) true).map Grid.toRows)
def box30373_13_gram18_right : Option (Grid 12) := box30373_13_gram18_rightRows.map Grid.ofRows
theorem box30373_13_gram18_right_eq : splitChild? row30373Orientation.signs box30373_13_gram0_right 0 0 0 5 (102846037786103) true = box30373_13_gram18_right := by decide +kernel

def box30373_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram18_right.bind (run row30373Orientation.signs 1 0x7053))).map Grid.toRows)
def box30373_13_gram42_run0 : Option (Grid 12) := box30373_13_gram42_run0Rows.map Grid.ofRows
theorem box30373_13_gram42_run0_eq : (box30373_13_gram18_right.bind (run row30373Orientation.signs 1 0x7053)) = box30373_13_gram42_run0 := by decide +kernel

theorem box30373_13_gram42_run : box30373_13_gram18_right.bind (run row30373Orientation.signs 1 0x7053) = box30373_13_gram42_run0 :=
  box30373_13_gram42_run0_eq

def box30373_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram42_run0 0 0 0 9 (168650330234646) false).map Grid.toRows)
def box30373_13_gram42_left : Option (Grid 12) := box30373_13_gram42_leftRows.map Grid.ofRows
theorem box30373_13_gram42_left_eq : splitChild? row30373Orientation.signs box30373_13_gram42_run0 0 0 0 9 (168650330234646) false = box30373_13_gram42_left := by decide +kernel

def box30373_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram42_run0 0 0 0 9 (168650330234646) true).map Grid.toRows)
def box30373_13_gram42_right : Option (Grid 12) := box30373_13_gram42_rightRows.map Grid.ofRows
theorem box30373_13_gram42_right_eq : splitChild? row30373Orientation.signs box30373_13_gram42_run0 0 0 0 9 (168650330234646) true = box30373_13_gram42_right := by decide +kernel

def box30373_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram42_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
def box30373_13_gram56_run0 : Option (Grid 12) := box30373_13_gram56_run0Rows.map Grid.ofRows
theorem box30373_13_gram56_run0_eq : (box30373_13_gram42_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_13_gram56_run0 := by decide +kernel

theorem box30373_13_gram56_run : box30373_13_gram42_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_13_gram56_run0 :=
  box30373_13_gram56_run0_eq

def box30373_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram56_run0 0 0 0 5 (134900270631387) false).map Grid.toRows)
def box30373_13_gram56_left : Option (Grid 12) := box30373_13_gram56_leftRows.map Grid.ofRows
theorem box30373_13_gram56_left_eq : splitChild? row30373Orientation.signs box30373_13_gram56_run0 0 0 0 5 (134900270631387) false = box30373_13_gram56_left := by decide +kernel

def box30373_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram56_run0 0 0 0 5 (134900270631387) true).map Grid.toRows)
def box30373_13_gram56_right : Option (Grid 12) := box30373_13_gram56_rightRows.map Grid.ofRows
theorem box30373_13_gram56_right_eq : splitChild? row30373Orientation.signs box30373_13_gram56_run0 0 0 0 5 (134900270631387) true = box30373_13_gram56_right := by decide +kernel

def box30373_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram56_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
def box30373_13_gram57_run0 : Option (Grid 12) := box30373_13_gram57_run0Rows.map Grid.ofRows
theorem box30373_13_gram57_run0_eq : (box30373_13_gram56_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_13_gram57_run0 := by decide +kernel

theorem box30373_13_gram57_run : box30373_13_gram56_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_13_gram57_run0 :=
  box30373_13_gram57_run0_eq

def box30373_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram57_run0 0 0 0 9 (188805158035109) false).map Grid.toRows)
def box30373_13_gram57_left : Option (Grid 12) := box30373_13_gram57_leftRows.map Grid.ofRows
theorem box30373_13_gram57_left_eq : splitChild? row30373Orientation.signs box30373_13_gram57_run0 0 0 0 9 (188805158035109) false = box30373_13_gram57_left := by decide +kernel

def box30373_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram57_run0 0 0 0 9 (188805158035109) true).map Grid.toRows)
def box30373_13_gram57_right : Option (Grid 12) := box30373_13_gram57_rightRows.map Grid.ofRows
theorem box30373_13_gram57_right_eq : splitChild? row30373Orientation.signs box30373_13_gram57_run0 0 0 0 9 (188805158035109) true = box30373_13_gram57_right := by decide +kernel

def box30373_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram57_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
def box30373_13_gram71_run0 : Option (Grid 12) := box30373_13_gram71_run0Rows.map Grid.ofRows
theorem box30373_13_gram71_run0_eq : (box30373_13_gram57_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_13_gram71_run0 := by decide +kernel

theorem box30373_13_gram71_run : box30373_13_gram57_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_13_gram71_run0 :=
  box30373_13_gram71_run0_eq

def box30373_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram71_run0 0 0 0 5 (118873154208745) false).map Grid.toRows)
def box30373_13_gram71_left : Option (Grid 12) := box30373_13_gram71_leftRows.map Grid.ofRows
theorem box30373_13_gram71_left_eq : splitChild? row30373Orientation.signs box30373_13_gram71_run0 0 0 0 5 (118873154208745) false = box30373_13_gram71_left := by decide +kernel

def box30373_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram71_run0 0 0 0 5 (118873154208745) true).map Grid.toRows)
def box30373_13_gram71_right : Option (Grid 12) := box30373_13_gram71_rightRows.map Grid.ofRows
theorem box30373_13_gram71_right_eq : splitChild? row30373Orientation.signs box30373_13_gram71_run0 0 0 0 5 (118873154208745) true = box30373_13_gram71_right := by decide +kernel

def box30373_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram71_right.bind (run row30373Orientation.signs 7 0x9583987082707120705340512150))).map Grid.toRows)
def box30373_13_gram79_run0 : Option (Grid 12) := box30373_13_gram79_run0Rows.map Grid.ofRows
theorem box30373_13_gram79_run0_eq : (box30373_13_gram71_right.bind (run row30373Orientation.signs 7 0x9583987082707120705340512150)) = box30373_13_gram79_run0 := by decide +kernel

theorem box30373_13_gram79_run : box30373_13_gram71_right.bind (run row30373Orientation.signs 7 0x9583987082707120705340512150) = box30373_13_gram79_run0 :=
  box30373_13_gram79_run0_eq

def box30373_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram79_run0 0 0 0 9 (198882571935341) false).map Grid.toRows)
def box30373_13_gram79_left : Option (Grid 12) := box30373_13_gram79_leftRows.map Grid.ofRows
theorem box30373_13_gram79_left_eq : splitChild? row30373Orientation.signs box30373_13_gram79_run0 0 0 0 9 (198882571935341) false = box30373_13_gram79_left := by decide +kernel

def box30373_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram79_run0 0 0 0 9 (198882571935341) true).map Grid.toRows)
def box30373_13_gram79_right : Option (Grid 12) := box30373_13_gram79_rightRows.map Grid.ofRows
theorem box30373_13_gram79_right_eq : splitChild? row30373Orientation.signs box30373_13_gram79_run0 0 0 0 9 (198882571935341) true = box30373_13_gram79_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
