module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box21998_6_start : Option (Grid 12) := box21998_6_startRows.map Grid.ofRows
theorem box21998_6_start_eq : (some (angleStart row21998Pattern row21998Cuts (206004498580110, 206373934487043))) = box21998_6_start := by decide +kernel

def box21998_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_start.bind (run row21998Orientation.signs 21 0x213032102153b1322130321021303210b253215321303210b275b7532153213032102153853121303210))).map Grid.toRows)
def box21998_6_gram0_run0 : Option (Grid 12) := box21998_6_gram0_run0Rows.map Grid.ofRows
theorem box21998_6_gram0_run0_eq : (box21998_6_start.bind (run row21998Orientation.signs 21 0x213032102153b1322130321021303210b253215321303210b275b7532153213032102153853121303210)) = box21998_6_gram0_run0 := by decide +kernel

theorem box21998_6_gram0_run : box21998_6_start.bind (run row21998Orientation.signs 21 0x213032102153b1322130321021303210b253215321303210b275b7532153213032102153853121303210) = box21998_6_gram0_run0 :=
  box21998_6_gram0_run0_eq

def box21998_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram0_run0 0 0 0 8 (115447380884958) false).map Grid.toRows)
def box21998_6_gram0_left : Option (Grid 12) := box21998_6_gram0_leftRows.map Grid.ofRows
theorem box21998_6_gram0_left_eq : splitChild? row21998Orientation.signs box21998_6_gram0_run0 0 0 0 8 (115447380884958) false = box21998_6_gram0_left := by decide +kernel

def box21998_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram0_run0 0 0 0 8 (115447380884958) true).map Grid.toRows)
def box21998_6_gram0_right : Option (Grid 12) := box21998_6_gram0_rightRows.map Grid.ofRows
theorem box21998_6_gram0_right_eq : splitChild? row21998Orientation.signs box21998_6_gram0_run0 0 0 0 8 (115447380884958) true = box21998_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
