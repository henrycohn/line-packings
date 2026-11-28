module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30251_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box30251_2_start : Option (Grid 12) := box30251_2_startRows.map Grid.ofRows
theorem box30251_2_start_eq : (some (angleStart row30251Pattern row30251Cuts (204526754952379, 204896190859312))) = box30251_2_start := by decide +kernel

def box30251_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_start.bind (run row30251Orientation.signs 6 0x6582a852a652826565823180))).map Grid.toRows)
def box30251_2_gram0_run0 : Option (Grid 12) := box30251_2_gram0_run0Rows.map Grid.ofRows
theorem box30251_2_gram0_run0_eq : (box30251_2_start.bind (run row30251Orientation.signs 6 0x6582a852a652826565823180)) = box30251_2_gram0_run0 := by decide +kernel

theorem box30251_2_gram0_run : box30251_2_start.bind (run row30251Orientation.signs 6 0x6582a852a652826565823180) = box30251_2_gram0_run0 :=
  box30251_2_gram0_run0_eq

def box30251_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
def box30251_2_gram0_left : Option (Grid 12) := box30251_2_gram0_leftRows.map Grid.ofRows
theorem box30251_2_gram0_left_eq : splitChild? row30251Orientation.signs box30251_2_gram0_run0 0 0 0 5 (110324860391599) false = box30251_2_gram0_left := by decide +kernel

def box30251_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
def box30251_2_gram0_right : Option (Grid 12) := box30251_2_gram0_rightRows.map Grid.ofRows
theorem box30251_2_gram0_right_eq : splitChild? row30251Orientation.signs box30251_2_gram0_run0 0 0 0 5 (110324860391599) true = box30251_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
