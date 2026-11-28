module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27702_3_start : Option (Grid 12) := box27702_3_startRows.map Grid.ofRows
theorem box27702_3_start_eq : (some (angleStart row27702Pattern row27702Cuts (204896190859312, 205265626766245))) = box27702_3_start := by decide +kernel

def box27702_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_start.bind (run row27702Orientation.signs 16 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b195b0419140))).map Grid.toRows)
def box27702_3_gram0_run0 : Option (Grid 12) := box27702_3_gram0_run0Rows.map Grid.ofRows
theorem box27702_3_gram0_run0_eq : (box27702_3_start.bind (run row27702Orientation.signs 16 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b195b0419140)) = box27702_3_gram0_run0 := by decide +kernel

theorem box27702_3_gram0_run : box27702_3_start.bind (run row27702Orientation.signs 16 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b195b0419140) = box27702_3_gram0_run0 :=
  box27702_3_gram0_run0_eq

def box27702_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram0_run0 0 0 1 11 (105245734053838) false).map Grid.toRows)
def box27702_3_gram0_left : Option (Grid 12) := box27702_3_gram0_leftRows.map Grid.ofRows
theorem box27702_3_gram0_left_eq : splitChild? row27702Orientation.signs box27702_3_gram0_run0 0 0 1 11 (105245734053838) false = box27702_3_gram0_left := by decide +kernel

def box27702_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram0_run0 0 0 1 11 (105245734053838) true).map Grid.toRows)
def box27702_3_gram0_right : Option (Grid 12) := box27702_3_gram0_rightRows.map Grid.ofRows
theorem box27702_3_gram0_right_eq : splitChild? row27702Orientation.signs box27702_3_gram0_run0 0 0 1 11 (105245734053838) true = box27702_3_gram0_right := by decide +kernel

theorem box27702_3_gram1_run : box27702_3_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram0_left

def box27702_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram0_left 0 0 3 11 (-124132867808171) false).map Grid.toRows)
def box27702_3_gram1_left : Option (Grid 12) := box27702_3_gram1_leftRows.map Grid.ofRows
theorem box27702_3_gram1_left_eq : splitChild? row27702Orientation.signs box27702_3_gram0_left 0 0 3 11 (-124132867808171) false = box27702_3_gram1_left := by decide +kernel

def box27702_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram0_left 0 0 3 11 (-124132867808171) true).map Grid.toRows)
def box27702_3_gram1_right : Option (Grid 12) := box27702_3_gram1_rightRows.map Grid.ofRows
theorem box27702_3_gram1_right_eq : splitChild? row27702Orientation.signs box27702_3_gram0_left 0 0 3 11 (-124132867808171) true = box27702_3_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
