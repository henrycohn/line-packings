module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box22706_1_start : Option (Grid 12) := box22706_1_startRows.map Grid.ofRows
theorem box22706_1_start_eq : (some (angleStart row22706Pattern row22706Cuts (204157319045446, 204526754952379))) = box22706_1_start := by decide +kernel

def box22706_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_start.bind (run row22706Orientation.signs 12 0x213032102153321021532130321021538571853164904390))).map Grid.toRows)
def box22706_1_gram0_run0 : Option (Grid 12) := box22706_1_gram0_run0Rows.map Grid.ofRows
theorem box22706_1_gram0_run0_eq : (box22706_1_start.bind (run row22706Orientation.signs 12 0x213032102153321021532130321021538571853164904390)) = box22706_1_gram0_run0 := by decide +kernel

theorem box22706_1_gram0_run : box22706_1_start.bind (run row22706Orientation.signs 12 0x213032102153321021532130321021538571853164904390) = box22706_1_gram0_run0 :=
  box22706_1_gram0_run0_eq

def box22706_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram0_run0 0 0 4 5 (112005162850217) false).map Grid.toRows)
def box22706_1_gram0_left : Option (Grid 12) := box22706_1_gram0_leftRows.map Grid.ofRows
theorem box22706_1_gram0_left_eq : splitChild? row22706Orientation.signs box22706_1_gram0_run0 0 0 4 5 (112005162850217) false = box22706_1_gram0_left := by decide +kernel

def box22706_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram0_run0 0 0 4 5 (112005162850217) true).map Grid.toRows)
def box22706_1_gram0_right : Option (Grid 12) := box22706_1_gram0_rightRows.map Grid.ofRows
theorem box22706_1_gram0_right_eq : splitChild? row22706Orientation.signs box22706_1_gram0_run0 0 0 4 5 (112005162850217) true = box22706_1_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
