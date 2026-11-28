module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21891 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21891_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21891Pattern row21891Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box21891_3_start : Option (Grid 12) := box21891_3_startRows.map Grid.ofRows
theorem box21891_3_start_eq : (some (angleStart row21891Pattern row21891Cuts (204896190859312, 205265626766245))) = box21891_3_start := by decide +kernel

def box21891_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_start.bind (run row21891Orientation.signs 2 0x95a68531))).map Grid.toRows)
def box21891_3_gram0_run0 : Option (Grid 12) := box21891_3_gram0_run0Rows.map Grid.ofRows
theorem box21891_3_gram0_run0_eq : (box21891_3_start.bind (run row21891Orientation.signs 2 0x95a68531)) = box21891_3_gram0_run0 := by decide +kernel

theorem box21891_3_gram0_run : box21891_3_start.bind (run row21891Orientation.signs 2 0x95a68531) = box21891_3_gram0_run0 :=
  box21891_3_gram0_run0_eq

def box21891_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram0_run0 0 0 2 4 (-105450328719813) false).map Grid.toRows)
def box21891_3_gram0_left : Option (Grid 12) := box21891_3_gram0_leftRows.map Grid.ofRows
theorem box21891_3_gram0_left_eq : splitChild? row21891Orientation.signs box21891_3_gram0_run0 0 0 2 4 (-105450328719813) false = box21891_3_gram0_left := by decide +kernel

def box21891_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram0_run0 0 0 2 4 (-105450328719813) true).map Grid.toRows)
def box21891_3_gram0_right : Option (Grid 12) := box21891_3_gram0_rightRows.map Grid.ofRows
theorem box21891_3_gram0_right_eq : splitChild? row21891Orientation.signs box21891_3_gram0_run0 0 0 2 4 (-105450328719813) true = box21891_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
