module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27758_3_start : Option (Grid 12) := box27758_3_startRows.map Grid.ofRows
theorem box27758_3_start_eq : (some (angleStart row27758Pattern row27758Cuts (204896190859312, 205265626766245))) = box27758_3_start := by decide +kernel

def box27758_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_start.bind (run row27758Orientation.signs 10 0x213032102130321021303210b398915385312130))).map Grid.toRows)
def box27758_3_gram0_run0 : Option (Grid 12) := box27758_3_gram0_run0Rows.map Grid.ofRows
theorem box27758_3_gram0_run0_eq : (box27758_3_start.bind (run row27758Orientation.signs 10 0x213032102130321021303210b398915385312130)) = box27758_3_gram0_run0 := by decide +kernel

theorem box27758_3_gram0_run : box27758_3_start.bind (run row27758Orientation.signs 10 0x213032102130321021303210b398915385312130) = box27758_3_gram0_run0 :=
  box27758_3_gram0_run0_eq

def box27758_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_run0 0 0 4 6 (-113378073571005) false).map Grid.toRows)
def box27758_3_gram0_left : Option (Grid 12) := box27758_3_gram0_leftRows.map Grid.ofRows
theorem box27758_3_gram0_left_eq : splitChild? row27758Orientation.signs box27758_3_gram0_run0 0 0 4 6 (-113378073571005) false = box27758_3_gram0_left := by decide +kernel

def box27758_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_run0 0 0 4 6 (-113378073571005) true).map Grid.toRows)
def box27758_3_gram0_right : Option (Grid 12) := box27758_3_gram0_rightRows.map Grid.ofRows
theorem box27758_3_gram0_right_eq : splitChild? row27758Orientation.signs box27758_3_gram0_run0 0 0 4 6 (-113378073571005) true = box27758_3_gram0_right := by decide +kernel

theorem box27758_3_gram20_run : box27758_3_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram0_right

def box27758_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_right 0 0 1 9 (126192800193955) false).map Grid.toRows)
def box27758_3_gram20_left : Option (Grid 12) := box27758_3_gram20_leftRows.map Grid.ofRows
theorem box27758_3_gram20_left_eq : splitChild? row27758Orientation.signs box27758_3_gram0_right 0 0 1 9 (126192800193955) false = box27758_3_gram20_left := by decide +kernel

def box27758_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram0_right 0 0 1 9 (126192800193955) true).map Grid.toRows)
def box27758_3_gram20_right : Option (Grid 12) := box27758_3_gram20_rightRows.map Grid.ofRows
theorem box27758_3_gram20_right_eq : splitChild? row27758Orientation.signs box27758_3_gram0_right 0 0 1 9 (126192800193955) true = box27758_3_gram20_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
