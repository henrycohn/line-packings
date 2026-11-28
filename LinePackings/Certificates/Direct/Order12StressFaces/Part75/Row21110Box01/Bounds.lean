module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box21110_1_start : Option (Grid 12) := box21110_1_startRows.map Grid.ofRows
theorem box21110_1_start_eq : (some (angleStart row21110Pattern row21110Cuts (204157319045446, 204526754952379))) = box21110_1_start := by decide +kernel

def box21110_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_start.bind (run row21110Orientation.signs 15 0x543242312130321084634253215386439043853132606340213063103210))).map Grid.toRows)
def box21110_1_gram0_run0 : Option (Grid 12) := box21110_1_gram0_run0Rows.map Grid.ofRows
theorem box21110_1_gram0_run0_eq : (box21110_1_start.bind (run row21110Orientation.signs 15 0x543242312130321084634253215386439043853132606340213063103210)) = box21110_1_gram0_run0 := by decide +kernel

theorem box21110_1_gram0_run : box21110_1_start.bind (run row21110Orientation.signs 15 0x543242312130321084634253215386439043853132606340213063103210) = box21110_1_gram0_run0 :=
  box21110_1_gram0_run0_eq

def box21110_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram0_run0 0 0 0 7 (124538470671852) false).map Grid.toRows)
def box21110_1_gram0_left : Option (Grid 12) := box21110_1_gram0_leftRows.map Grid.ofRows
theorem box21110_1_gram0_left_eq : splitChild? row21110Orientation.signs box21110_1_gram0_run0 0 0 0 7 (124538470671852) false = box21110_1_gram0_left := by decide +kernel

def box21110_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram0_run0 0 0 0 7 (124538470671852) true).map Grid.toRows)
def box21110_1_gram0_right : Option (Grid 12) := box21110_1_gram0_rightRows.map Grid.ofRows
theorem box21110_1_gram0_right_eq : splitChild? row21110Orientation.signs box21110_1_gram0_run0 0 0 0 7 (124538470671852) true = box21110_1_gram0_right := by decide +kernel

def box21110_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram0_right.bind (run row21110Orientation.signs 6 0x213032102153213032102153))).map Grid.toRows)
def box21110_1_gram4_run0 : Option (Grid 12) := box21110_1_gram4_run0Rows.map Grid.ofRows
theorem box21110_1_gram4_run0_eq : (box21110_1_gram0_right.bind (run row21110Orientation.signs 6 0x213032102153213032102153)) = box21110_1_gram4_run0 := by decide +kernel

theorem box21110_1_gram4_run : box21110_1_gram0_right.bind (run row21110Orientation.signs 6 0x213032102153213032102153) = box21110_1_gram4_run0 :=
  box21110_1_gram4_run0_eq

def box21110_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_run0 0 0 0 7 (164532612812115) false).map Grid.toRows)
def box21110_1_gram4_left : Option (Grid 12) := box21110_1_gram4_leftRows.map Grid.ofRows
theorem box21110_1_gram4_left_eq : splitChild? row21110Orientation.signs box21110_1_gram4_run0 0 0 0 7 (164532612812115) false = box21110_1_gram4_left := by decide +kernel

def box21110_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_run0 0 0 0 7 (164532612812115) true).map Grid.toRows)
def box21110_1_gram4_right : Option (Grid 12) := box21110_1_gram4_rightRows.map Grid.ofRows
theorem box21110_1_gram4_right_eq : splitChild? row21110Orientation.signs box21110_1_gram4_run0 0 0 0 7 (164532612812115) true = box21110_1_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
