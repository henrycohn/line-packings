module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27704_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27704_12_start : Option (Grid 12) := box27704_12_startRows.map Grid.ofRows
theorem box27704_12_start_eq : (some (angleStart row27704Pattern row27704Cuts (208221114021707, 208590549928640))) = box27704_12_start := by decide +kernel

def box27704_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_start.bind (run row27704Orientation.signs 5 0x3210213032102130b963))).map Grid.toRows)
def box27704_12_gram0_run0 : Option (Grid 12) := box27704_12_gram0_run0Rows.map Grid.ofRows
theorem box27704_12_gram0_run0_eq : (box27704_12_start.bind (run row27704Orientation.signs 5 0x3210213032102130b963)) = box27704_12_gram0_run0 := by decide +kernel

theorem box27704_12_gram0_run : box27704_12_start.bind (run row27704Orientation.signs 5 0x3210213032102130b963) = box27704_12_gram0_run0 :=
  box27704_12_gram0_run0_eq

def box27704_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_run0 0 0 0 8 (119621583717204) false).map Grid.toRows)
def box27704_12_gram0_left : Option (Grid 12) := box27704_12_gram0_leftRows.map Grid.ofRows
theorem box27704_12_gram0_left_eq : splitChild? row27704Orientation.signs box27704_12_gram0_run0 0 0 0 8 (119621583717204) false = box27704_12_gram0_left := by decide +kernel

def box27704_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_run0 0 0 0 8 (119621583717204) true).map Grid.toRows)
def box27704_12_gram0_right : Option (Grid 12) := box27704_12_gram0_rightRows.map Grid.ofRows
theorem box27704_12_gram0_right_eq : splitChild? row27704Orientation.signs box27704_12_gram0_run0 0 0 0 8 (119621583717204) true = box27704_12_gram0_right := by decide +kernel

theorem box27704_12_gram1_run : box27704_12_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram0_left

def box27704_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_left 0 0 2 3 (90789704913072) false).map Grid.toRows)
def box27704_12_gram1_left : Option (Grid 12) := box27704_12_gram1_leftRows.map Grid.ofRows
theorem box27704_12_gram1_left_eq : splitChild? row27704Orientation.signs box27704_12_gram0_left 0 0 2 3 (90789704913072) false = box27704_12_gram1_left := by decide +kernel

def box27704_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_left 0 0 2 3 (90789704913072) true).map Grid.toRows)
def box27704_12_gram1_right : Option (Grid 12) := box27704_12_gram1_rightRows.map Grid.ofRows
theorem box27704_12_gram1_right_eq : splitChild? row27704Orientation.signs box27704_12_gram0_left 0 0 2 3 (90789704913072) true = box27704_12_gram1_right := by decide +kernel

theorem box27704_12_gram2_run : box27704_12_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram1_left

def box27704_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram1_left 0 0 0 8 (75137100611486) false).map Grid.toRows)
def box27704_12_gram2_left : Option (Grid 12) := box27704_12_gram2_leftRows.map Grid.ofRows
theorem box27704_12_gram2_left_eq : splitChild? row27704Orientation.signs box27704_12_gram1_left 0 0 0 8 (75137100611486) false = box27704_12_gram2_left := by decide +kernel

def box27704_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram1_left 0 0 0 8 (75137100611486) true).map Grid.toRows)
def box27704_12_gram2_right : Option (Grid 12) := box27704_12_gram2_rightRows.map Grid.ofRows
theorem box27704_12_gram2_right_eq : splitChild? row27704Orientation.signs box27704_12_gram1_left 0 0 0 8 (75137100611486) true = box27704_12_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
