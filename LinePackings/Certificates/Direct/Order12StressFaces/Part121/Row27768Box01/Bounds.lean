module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box27768_1_start : Option (Grid 12) := box27768_1_startRows.map Grid.ofRows
theorem box27768_1_start_eq : (some (angleStart row27768Pattern row27768Cuts (204157319045446, 204526754952379))) = box27768_1_start := by decide +kernel

def box27768_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_start.bind (run row27768Orientation.signs 12 0x21303210213032102130321021303210926487a175a18230))).map Grid.toRows)
def box27768_1_gram0_run0 : Option (Grid 12) := box27768_1_gram0_run0Rows.map Grid.ofRows
theorem box27768_1_gram0_run0_eq : (box27768_1_start.bind (run row27768Orientation.signs 12 0x21303210213032102130321021303210926487a175a18230)) = box27768_1_gram0_run0 := by decide +kernel

theorem box27768_1_gram0_run : box27768_1_start.bind (run row27768Orientation.signs 12 0x21303210213032102130321021303210926487a175a18230) = box27768_1_gram0_run0 :=
  box27768_1_gram0_run0_eq

def box27768_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_run0 0 0 0 5 (112005162850217) false).map Grid.toRows)
def box27768_1_gram0_left : Option (Grid 12) := box27768_1_gram0_leftRows.map Grid.ofRows
theorem box27768_1_gram0_left_eq : splitChild? row27768Orientation.signs box27768_1_gram0_run0 0 0 0 5 (112005162850217) false = box27768_1_gram0_left := by decide +kernel

def box27768_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_run0 0 0 0 5 (112005162850217) true).map Grid.toRows)
def box27768_1_gram0_right : Option (Grid 12) := box27768_1_gram0_rightRows.map Grid.ofRows
theorem box27768_1_gram0_right_eq : splitChild? row27768Orientation.signs box27768_1_gram0_run0 0 0 0 5 (112005162850217) true = box27768_1_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
