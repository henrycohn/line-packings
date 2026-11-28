module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box22706_2_start : Option (Grid 12) := box22706_2_startRows.map Grid.ofRows
theorem box22706_2_start_eq : (some (angleStart row22706Pattern row22706Cuts (204526754952379, 204896190859312))) = box22706_2_start := by decide +kernel

def box22706_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_start.bind (run row22706Orientation.signs 7 0x2153857185316490439021303210))).map Grid.toRows)
def box22706_2_gram0_run0 : Option (Grid 12) := box22706_2_gram0_run0Rows.map Grid.ofRows
theorem box22706_2_gram0_run0_eq : (box22706_2_start.bind (run row22706Orientation.signs 7 0x2153857185316490439021303210)) = box22706_2_gram0_run0 := by decide +kernel

theorem box22706_2_gram0_run : box22706_2_start.bind (run row22706Orientation.signs 7 0x2153857185316490439021303210) = box22706_2_gram0_run0 :=
  box22706_2_gram0_run0_eq

def box22706_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram0_run0 0 0 4 5 (112690954108126) false).map Grid.toRows)
def box22706_2_gram0_left : Option (Grid 12) := box22706_2_gram0_leftRows.map Grid.ofRows
theorem box22706_2_gram0_left_eq : splitChild? row22706Orientation.signs box22706_2_gram0_run0 0 0 4 5 (112690954108126) false = box22706_2_gram0_left := by decide +kernel

def box22706_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram0_run0 0 0 4 5 (112690954108126) true).map Grid.toRows)
def box22706_2_gram0_right : Option (Grid 12) := box22706_2_gram0_rightRows.map Grid.ofRows
theorem box22706_2_gram0_right_eq : splitChild? row22706Orientation.signs box22706_2_gram0_run0 0 0 4 5 (112690954108126) true = box22706_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
