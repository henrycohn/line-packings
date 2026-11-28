module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27785_2_start : Option (Grid 12) := box27785_2_startRows.map Grid.ofRows
theorem box27785_2_start_eq : (some (angleStart row27785Pattern row27785Cuts (204526754952379, 204896190859312))) = box27785_2_start := by decide +kernel

def box27785_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_start.bind (run row27785Orientation.signs 8 0x3210b27676b221303210b27682714390))).map Grid.toRows)
def box27785_2_gram0_run0 : Option (Grid 12) := box27785_2_gram0_run0Rows.map Grid.ofRows
theorem box27785_2_gram0_run0_eq : (box27785_2_start.bind (run row27785Orientation.signs 8 0x3210b27676b221303210b27682714390)) = box27785_2_gram0_run0 := by decide +kernel

theorem box27785_2_gram0_run : box27785_2_start.bind (run row27785Orientation.signs 8 0x3210b27676b221303210b27682714390) = box27785_2_gram0_run0 :=
  box27785_2_gram0_run0_eq

def box27785_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram0_run0 0 0 4 8 (-106293478132321) false).map Grid.toRows)
def box27785_2_gram0_left : Option (Grid 12) := box27785_2_gram0_leftRows.map Grid.ofRows
theorem box27785_2_gram0_left_eq : splitChild? row27785Orientation.signs box27785_2_gram0_run0 0 0 4 8 (-106293478132321) false = box27785_2_gram0_left := by decide +kernel

def box27785_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram0_run0 0 0 4 8 (-106293478132321) true).map Grid.toRows)
def box27785_2_gram0_right : Option (Grid 12) := box27785_2_gram0_rightRows.map Grid.ofRows
theorem box27785_2_gram0_right_eq : splitChild? row27785Orientation.signs box27785_2_gram0_run0 0 0 4 8 (-106293478132321) true = box27785_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
