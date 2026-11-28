module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box12133_0_start : Option (Grid 12) := box12133_0_startRows.map Grid.ofRows
theorem box12133_0_start_eq : (some (angleStart row12133Pattern row12133Cuts (203787883138514, 204157319045446))) = box12133_0_start := by decide +kernel

def box12133_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173))).map Grid.toRows)
def box12133_0_gram0_run0 : Option (Grid 12) := box12133_0_gram0_run0Rows.map Grid.ofRows
theorem box12133_0_gram0_run0_eq : (box12133_0_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173)) = box12133_0_gram0_run0 := by decide +kernel

theorem box12133_0_gram0_run : box12133_0_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173) = box12133_0_gram0_run0 :=
  box12133_0_gram0_run0_eq

def box12133_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram0_run0 0 0 1 10 (108883598559678) false).map Grid.toRows)
def box12133_0_gram0_left : Option (Grid 12) := box12133_0_gram0_leftRows.map Grid.ofRows
theorem box12133_0_gram0_left_eq : splitChild? row12133Orientation.signs box12133_0_gram0_run0 0 0 1 10 (108883598559678) false = box12133_0_gram0_left := by decide +kernel

def box12133_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram0_run0 0 0 1 10 (108883598559678) true).map Grid.toRows)
def box12133_0_gram0_right : Option (Grid 12) := box12133_0_gram0_rightRows.map Grid.ofRows
theorem box12133_0_gram0_right_eq : splitChild? row12133Orientation.signs box12133_0_gram0_run0 0 0 1 10 (108883598559678) true = box12133_0_gram0_right := by decide +kernel

theorem box12133_0_gram1_run : box12133_0_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram0_left

def box12133_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram0_left 0 0 1 8 (111320701832466) false).map Grid.toRows)
def box12133_0_gram1_left : Option (Grid 12) := box12133_0_gram1_leftRows.map Grid.ofRows
theorem box12133_0_gram1_left_eq : splitChild? row12133Orientation.signs box12133_0_gram0_left 0 0 1 8 (111320701832466) false = box12133_0_gram1_left := by decide +kernel

def box12133_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram0_left 0 0 1 8 (111320701832466) true).map Grid.toRows)
def box12133_0_gram1_right : Option (Grid 12) := box12133_0_gram1_rightRows.map Grid.ofRows
theorem box12133_0_gram1_right_eq : splitChild? row12133Orientation.signs box12133_0_gram0_left 0 0 1 8 (111320701832466) true = box12133_0_gram1_right := by decide +kernel

theorem box12133_0_gram2_run : box12133_0_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram1_left

def box12133_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram1_left 0 0 4 8 (92857791537020) false).map Grid.toRows)
def box12133_0_gram2_left : Option (Grid 12) := box12133_0_gram2_leftRows.map Grid.ofRows
theorem box12133_0_gram2_left_eq : splitChild? row12133Orientation.signs box12133_0_gram1_left 0 0 4 8 (92857791537020) false = box12133_0_gram2_left := by decide +kernel

def box12133_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram1_left 0 0 4 8 (92857791537020) true).map Grid.toRows)
def box12133_0_gram2_right : Option (Grid 12) := box12133_0_gram2_rightRows.map Grid.ofRows
theorem box12133_0_gram2_right_eq : splitChild? row12133Orientation.signs box12133_0_gram1_left 0 0 4 8 (92857791537020) true = box12133_0_gram2_right := by decide +kernel

theorem box12133_0_gram55_run : box12133_0_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram1_right

def box12133_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram1_right 0 0 4 8 (92857791537020) false).map Grid.toRows)
def box12133_0_gram55_left : Option (Grid 12) := box12133_0_gram55_leftRows.map Grid.ofRows
theorem box12133_0_gram55_left_eq : splitChild? row12133Orientation.signs box12133_0_gram1_right 0 0 4 8 (92857791537020) false = box12133_0_gram55_left := by decide +kernel

def box12133_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram1_right 0 0 4 8 (92857791537020) true).map Grid.toRows)
def box12133_0_gram55_right : Option (Grid 12) := box12133_0_gram55_rightRows.map Grid.ofRows
theorem box12133_0_gram55_right_eq : splitChild? row12133Orientation.signs box12133_0_gram1_right 0 0 4 8 (92857791537020) true = box12133_0_gram55_right := by decide +kernel

theorem box12133_0_gram56_run : box12133_0_gram55_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram55_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram55_left

def box12133_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram55_left 0 0 1 10 (61246738316794) false).map Grid.toRows)
def box12133_0_gram56_left : Option (Grid 12) := box12133_0_gram56_leftRows.map Grid.ofRows
theorem box12133_0_gram56_left_eq : splitChild? row12133Orientation.signs box12133_0_gram55_left 0 0 1 10 (61246738316794) false = box12133_0_gram56_left := by decide +kernel

def box12133_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram55_left 0 0 1 10 (61246738316794) true).map Grid.toRows)
def box12133_0_gram56_right : Option (Grid 12) := box12133_0_gram56_rightRows.map Grid.ofRows
theorem box12133_0_gram56_right_eq : splitChild? row12133Orientation.signs box12133_0_gram55_left 0 0 1 10 (61246738316794) true = box12133_0_gram56_right := by decide +kernel

theorem box12133_0_gram57_run : box12133_0_gram56_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram56_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram56_left

def box12133_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram56_left 0 0 1 8 (157739010438956) false).map Grid.toRows)
def box12133_0_gram57_left : Option (Grid 12) := box12133_0_gram57_leftRows.map Grid.ofRows
theorem box12133_0_gram57_left_eq : splitChild? row12133Orientation.signs box12133_0_gram56_left 0 0 1 8 (157739010438956) false = box12133_0_gram57_left := by decide +kernel

def box12133_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram56_left 0 0 1 8 (157739010438956) true).map Grid.toRows)
def box12133_0_gram57_right : Option (Grid 12) := box12133_0_gram57_rightRows.map Grid.ofRows
theorem box12133_0_gram57_right_eq : splitChild? row12133Orientation.signs box12133_0_gram56_left 0 0 1 8 (157739010438956) true = box12133_0_gram57_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
