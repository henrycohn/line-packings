module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27773_3_start : Option (Grid 12) := box27773_3_startRows.map Grid.ofRows
theorem box27773_3_start_eq : (some (angleStart row27773Pattern row27773Cuts (204896190859312, 205265626766245))) = box27773_3_start := by decide +kernel

def box27773_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_start.bind (run row27773Orientation.signs 4 0xa781923021303210))).map Grid.toRows)
def box27773_3_gram0_run0 : Option (Grid 12) := box27773_3_gram0_run0Rows.map Grid.ofRows
theorem box27773_3_gram0_run0_eq : (box27773_3_start.bind (run row27773Orientation.signs 4 0xa781923021303210)) = box27773_3_gram0_run0 := by decide +kernel

theorem box27773_3_gram0_run : box27773_3_start.bind (run row27773Orientation.signs 4 0xa781923021303210) = box27773_3_gram0_run0 :=
  box27773_3_gram0_run0_eq

def box27773_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_run0 0 0 0 5 (113378073571005) false).map Grid.toRows)
def box27773_3_gram0_left : Option (Grid 12) := box27773_3_gram0_leftRows.map Grid.ofRows
theorem box27773_3_gram0_left_eq : splitChild? row27773Orientation.signs box27773_3_gram0_run0 0 0 0 5 (113378073571005) false = box27773_3_gram0_left := by decide +kernel

def box27773_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_run0 0 0 0 5 (113378073571005) true).map Grid.toRows)
def box27773_3_gram0_right : Option (Grid 12) := box27773_3_gram0_rightRows.map Grid.ofRows
theorem box27773_3_gram0_right_eq : splitChild? row27773Orientation.signs box27773_3_gram0_run0 0 0 0 5 (113378073571005) true = box27773_3_gram0_right := by decide +kernel

theorem box27773_3_gram1_run : box27773_3_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_3_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_3_gram0_left

def box27773_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_left 0 0 1 2 (83458715433106) false).map Grid.toRows)
def box27773_3_gram1_left : Option (Grid 12) := box27773_3_gram1_leftRows.map Grid.ofRows
theorem box27773_3_gram1_left_eq : splitChild? row27773Orientation.signs box27773_3_gram0_left 0 0 1 2 (83458715433106) false = box27773_3_gram1_left := by decide +kernel

def box27773_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_left 0 0 1 2 (83458715433106) true).map Grid.toRows)
def box27773_3_gram1_right : Option (Grid 12) := box27773_3_gram1_rightRows.map Grid.ofRows
theorem box27773_3_gram1_right_eq : splitChild? row27773Orientation.signs box27773_3_gram0_left 0 0 1 2 (83458715433106) true = box27773_3_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
