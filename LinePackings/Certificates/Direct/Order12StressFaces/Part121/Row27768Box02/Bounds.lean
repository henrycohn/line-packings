module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27768_2_start : Option (Grid 12) := box27768_2_startRows.map Grid.ofRows
theorem box27768_2_start_eq : (some (angleStart row27768Pattern row27768Cuts (204526754952379, 204896190859312))) = box27768_2_start := by decide +kernel

def box27768_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_start.bind (run row27768Orientation.signs 6 0x21303210213084a7926487a1))).map Grid.toRows)
def box27768_2_gram0_run0 : Option (Grid 12) := box27768_2_gram0_run0Rows.map Grid.ofRows
theorem box27768_2_gram0_run0_eq : (box27768_2_start.bind (run row27768Orientation.signs 6 0x21303210213084a7926487a1)) = box27768_2_gram0_run0 := by decide +kernel

theorem box27768_2_gram0_run : box27768_2_start.bind (run row27768Orientation.signs 6 0x21303210213084a7926487a1) = box27768_2_gram0_run0 :=
  box27768_2_gram0_run0_eq

def box27768_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_run0 0 0 0 5 (112690954108126) false).map Grid.toRows)
def box27768_2_gram0_left : Option (Grid 12) := box27768_2_gram0_leftRows.map Grid.ofRows
theorem box27768_2_gram0_left_eq : splitChild? row27768Orientation.signs box27768_2_gram0_run0 0 0 0 5 (112690954108126) false = box27768_2_gram0_left := by decide +kernel

def box27768_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_run0 0 0 0 5 (112690954108126) true).map Grid.toRows)
def box27768_2_gram0_right : Option (Grid 12) := box27768_2_gram0_rightRows.map Grid.ofRows
theorem box27768_2_gram0_right_eq : splitChild? row27768Orientation.signs box27768_2_gram0_run0 0 0 0 5 (112690954108126) true = box27768_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
