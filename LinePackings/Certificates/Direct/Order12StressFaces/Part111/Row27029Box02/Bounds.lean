module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27029_2_start : Option (Grid 12) := box27029_2_startRows.map Grid.ofRows
theorem box27029_2_start_eq : (some (angleStart row27029Pattern row27029Cuts (204526754952379, 204896190859312))) = box27029_2_start := by decide +kernel

def box27029_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_start.bind (run row27029Orientation.signs 7 0x502121505410321050212150b352))).map Grid.toRows)
def box27029_2_gram0_run0 : Option (Grid 12) := box27029_2_gram0_run0Rows.map Grid.ofRows
theorem box27029_2_gram0_run0_eq : (box27029_2_start.bind (run row27029Orientation.signs 7 0x502121505410321050212150b352)) = box27029_2_gram0_run0 := by decide +kernel

theorem box27029_2_gram0_run : box27029_2_start.bind (run row27029Orientation.signs 7 0x502121505410321050212150b352) = box27029_2_gram0_run0 :=
  box27029_2_gram0_run0_eq

def box27029_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram0_run0 0 0 1 11 (116213013286207) false).map Grid.toRows)
def box27029_2_gram0_left : Option (Grid 12) := box27029_2_gram0_leftRows.map Grid.ofRows
theorem box27029_2_gram0_left_eq : splitChild? row27029Orientation.signs box27029_2_gram0_run0 0 0 1 11 (116213013286207) false = box27029_2_gram0_left := by decide +kernel

def box27029_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram0_run0 0 0 1 11 (116213013286207) true).map Grid.toRows)
def box27029_2_gram0_right : Option (Grid 12) := box27029_2_gram0_rightRows.map Grid.ofRows
theorem box27029_2_gram0_right_eq : splitChild? row27029Orientation.signs box27029_2_gram0_run0 0 0 1 11 (116213013286207) true = box27029_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
