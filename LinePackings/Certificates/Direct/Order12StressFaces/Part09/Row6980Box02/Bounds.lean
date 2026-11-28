module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box6980_2_start : Option (Grid 12) := box6980_2_startRows.map Grid.ofRows
theorem box6980_2_start_eq : (some (angleStart row6980Pattern row6980Cuts (204526754952379, 204896190859312))) = box6980_2_start := by decide +kernel

def box6980_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_start.bind (run row6980Orientation.signs 8 0x507282617261213032103261217072612130))).map Grid.toRows)
def box6980_2_gram0_run0 : Option (Grid 12) := box6980_2_gram0_run0Rows.map Grid.ofRows
theorem box6980_2_gram0_run0_eq : (box6980_2_start.bind (run row6980Orientation.signs 8 0x507282617261213032103261217072612130)) = box6980_2_gram0_run0 := by decide +kernel

def box6980_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram0_run0.bind (run row6980Orientation.signs 1 0x5072))).map Grid.toRows)
def box6980_2_gram0_run8 : Option (Grid 12) := box6980_2_gram0_run8Rows.map Grid.ofRows
theorem box6980_2_gram0_run8_eq : (box6980_2_gram0_run0.bind (run row6980Orientation.signs 1 0x5072)) = box6980_2_gram0_run8 := by decide +kernel

theorem box6980_2_gram0_run : box6980_2_start.bind (run row6980Orientation.signs 9 0x507282617261213032103261217072612130) = box6980_2_gram0_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x507282617261213032103261217072612130 box6980_2_gram0_run0_eq (box6980_2_gram0_run8_eq)

def box6980_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram0_run8 0 0 1 5 (-43228553997040) false).map Grid.toRows)
def box6980_2_gram0_left : Option (Grid 12) := box6980_2_gram0_leftRows.map Grid.ofRows
theorem box6980_2_gram0_left_eq : splitChild? row6980Orientation.signs box6980_2_gram0_run8 0 0 1 5 (-43228553997040) false = box6980_2_gram0_left := by decide +kernel

def box6980_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram0_run8 0 0 1 5 (-43228553997040) true).map Grid.toRows)
def box6980_2_gram0_right : Option (Grid 12) := box6980_2_gram0_rightRows.map Grid.ofRows
theorem box6980_2_gram0_right_eq : splitChild? row6980Orientation.signs box6980_2_gram0_run8 0 0 1 5 (-43228553997040) true = box6980_2_gram0_right := by decide +kernel

theorem box6980_2_gram2_run : box6980_2_gram0_right.bind (run row6980Orientation.signs 0 0x0) = box6980_2_gram0_right :=
  run_from_zero row6980Orientation.signs 0 box6980_2_gram0_right

def box6980_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram0_right 0 0 3 4 (110324860391599) false).map Grid.toRows)
def box6980_2_gram2_left : Option (Grid 12) := box6980_2_gram2_leftRows.map Grid.ofRows
theorem box6980_2_gram2_left_eq : splitChild? row6980Orientation.signs box6980_2_gram0_right 0 0 3 4 (110324860391599) false = box6980_2_gram2_left := by decide +kernel

def box6980_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram0_right 0 0 3 4 (110324860391599) true).map Grid.toRows)
def box6980_2_gram2_right : Option (Grid 12) := box6980_2_gram2_rightRows.map Grid.ofRows
theorem box6980_2_gram2_right_eq : splitChild? row6980Orientation.signs box6980_2_gram0_right 0 0 3 4 (110324860391599) true = box6980_2_gram2_right := by decide +kernel

theorem box6980_2_gram3_run : box6980_2_gram2_left.bind (run row6980Orientation.signs 0 0x0) = box6980_2_gram2_left :=
  run_from_zero row6980Orientation.signs 0 box6980_2_gram2_left

def box6980_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram2_left 0 0 3 5 (-82582956958689) false).map Grid.toRows)
def box6980_2_gram3_left : Option (Grid 12) := box6980_2_gram3_leftRows.map Grid.ofRows
theorem box6980_2_gram3_left_eq : splitChild? row6980Orientation.signs box6980_2_gram2_left 0 0 3 5 (-82582956958689) false = box6980_2_gram3_left := by decide +kernel

def box6980_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_2_gram2_left 0 0 3 5 (-82582956958689) true).map Grid.toRows)
def box6980_2_gram3_right : Option (Grid 12) := box6980_2_gram3_rightRows.map Grid.ofRows
theorem box6980_2_gram3_right_eq : splitChild? row6980Orientation.signs box6980_2_gram2_left 0 0 3 5 (-82582956958689) true = box6980_2_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
