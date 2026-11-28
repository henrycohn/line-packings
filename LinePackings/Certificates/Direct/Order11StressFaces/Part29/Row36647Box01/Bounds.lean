module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
def box36647_1_start : Option (Grid 11) := box36647_1_startRows.map Grid.ofRows
theorem box36647_1_start_eq : (some (angleStart row36647Pattern row36647Cuts (194647598996347, 195077464062342))) = box36647_1_start := by decide +kernel

theorem box36647_1_gram0_run : box36647_1_start.bind (run row36647Orientation.signs 0 0x0) = box36647_1_start :=
  run_from_zero row36647Orientation.signs 0 box36647_1_start

def box36647_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_start 0 0 4 5 (91405350363414) false).map Grid.toRows)
def box36647_1_gram0_left : Option (Grid 11) := box36647_1_gram0_leftRows.map Grid.ofRows
theorem box36647_1_gram0_left_eq : splitChild? row36647Orientation.signs box36647_1_start 0 0 4 5 (91405350363414) false = box36647_1_gram0_left := by decide +kernel

def box36647_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_start 0 0 4 5 (91405350363414) true).map Grid.toRows)
def box36647_1_gram0_right : Option (Grid 11) := box36647_1_gram0_rightRows.map Grid.ofRows
theorem box36647_1_gram0_right_eq : splitChild? row36647Orientation.signs box36647_1_start 0 0 4 5 (91405350363414) true = box36647_1_gram0_right := by decide +kernel

theorem box36647_1_gram1_run : box36647_1_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram0_left

def box36647_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram0_left 0 0 4 6 (-91405350363414) false).map Grid.toRows)
def box36647_1_gram1_left : Option (Grid 11) := box36647_1_gram1_leftRows.map Grid.ofRows
theorem box36647_1_gram1_left_eq : splitChild? row36647Orientation.signs box36647_1_gram0_left 0 0 4 6 (-91405350363414) false = box36647_1_gram1_left := by decide +kernel

def box36647_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram0_left 0 0 4 6 (-91405350363414) true).map Grid.toRows)
def box36647_1_gram1_right : Option (Grid 11) := box36647_1_gram1_rightRows.map Grid.ofRows
theorem box36647_1_gram1_right_eq : splitChild? row36647Orientation.signs box36647_1_gram0_left 0 0 4 6 (-91405350363414) true = box36647_1_gram1_right := by decide +kernel

theorem box36647_1_gram2_run : box36647_1_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram1_left

def box36647_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram1_left 0 0 5 6 (91405350363414) false).map Grid.toRows)
def box36647_1_gram2_left : Option (Grid 11) := box36647_1_gram2_leftRows.map Grid.ofRows
theorem box36647_1_gram2_left_eq : splitChild? row36647Orientation.signs box36647_1_gram1_left 0 0 5 6 (91405350363414) false = box36647_1_gram2_left := by decide +kernel

def box36647_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram1_left 0 0 5 6 (91405350363414) true).map Grid.toRows)
def box36647_1_gram2_right : Option (Grid 11) := box36647_1_gram2_rightRows.map Grid.ofRows
theorem box36647_1_gram2_right_eq : splitChild? row36647Orientation.signs box36647_1_gram1_left 0 0 5 6 (91405350363414) true = box36647_1_gram2_right := by decide +kernel

def box36647_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_1_gram3_run0 : Option (Grid 11) := box36647_1_gram3_run0Rows.map Grid.ofRows
theorem box36647_1_gram3_run0_eq : (box36647_1_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_1_gram3_run0 := by decide +kernel

theorem box36647_1_gram3_run : box36647_1_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_1_gram3_run0 :=
  box36647_1_gram3_run0_eq

def box36647_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram3_run0 0 0 4 5 (39569293513950) false).map Grid.toRows)
def box36647_1_gram3_left : Option (Grid 11) := box36647_1_gram3_leftRows.map Grid.ofRows
theorem box36647_1_gram3_left_eq : splitChild? row36647Orientation.signs box36647_1_gram3_run0 0 0 4 5 (39569293513950) false = box36647_1_gram3_left := by decide +kernel

def box36647_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram3_run0 0 0 4 5 (39569293513950) true).map Grid.toRows)
def box36647_1_gram3_right : Option (Grid 11) := box36647_1_gram3_rightRows.map Grid.ofRows
theorem box36647_1_gram3_right_eq : splitChild? row36647Orientation.signs box36647_1_gram3_run0 0 0 4 5 (39569293513950) true = box36647_1_gram3_right := by decide +kernel

theorem box36647_1_gram60_run : box36647_1_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram2_right

def box36647_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram2_right 0 0 4 5 (39569293513950) false).map Grid.toRows)
def box36647_1_gram60_left : Option (Grid 11) := box36647_1_gram60_leftRows.map Grid.ofRows
theorem box36647_1_gram60_left_eq : splitChild? row36647Orientation.signs box36647_1_gram2_right 0 0 4 5 (39569293513950) false = box36647_1_gram60_left := by decide +kernel

def box36647_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram2_right 0 0 4 5 (39569293513950) true).map Grid.toRows)
def box36647_1_gram60_right : Option (Grid 11) := box36647_1_gram60_rightRows.map Grid.ofRows
theorem box36647_1_gram60_right_eq : splitChild? row36647Orientation.signs box36647_1_gram2_right 0 0 4 5 (39569293513950) true = box36647_1_gram60_right := by decide +kernel

def box36647_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram60_left.bind (run row36647Orientation.signs 3 0x9154a4514251))).map Grid.toRows)
def box36647_1_gram61_run0 : Option (Grid 11) := box36647_1_gram61_run0Rows.map Grid.ofRows
theorem box36647_1_gram61_run0_eq : (box36647_1_gram60_left.bind (run row36647Orientation.signs 3 0x9154a4514251)) = box36647_1_gram61_run0 := by decide +kernel

theorem box36647_1_gram61_run : box36647_1_gram60_left.bind (run row36647Orientation.signs 3 0x9154a4514251) = box36647_1_gram61_run0 :=
  box36647_1_gram61_run0_eq

def box36647_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram61_run0 0 0 4 6 (-143241407212878) false).map Grid.toRows)
def box36647_1_gram61_left : Option (Grid 11) := box36647_1_gram61_leftRows.map Grid.ofRows
theorem box36647_1_gram61_left_eq : splitChild? row36647Orientation.signs box36647_1_gram61_run0 0 0 4 6 (-143241407212878) false = box36647_1_gram61_left := by decide +kernel

def box36647_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram61_run0 0 0 4 6 (-143241407212878) true).map Grid.toRows)
def box36647_1_gram61_right : Option (Grid 11) := box36647_1_gram61_rightRows.map Grid.ofRows
theorem box36647_1_gram61_right_eq : splitChild? row36647Orientation.signs box36647_1_gram61_run0 0 0 4 6 (-143241407212878) true = box36647_1_gram61_right := by decide +kernel

def box36647_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram61_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_1_gram62_run0 : Option (Grid 11) := box36647_1_gram62_run0Rows.map Grid.ofRows
theorem box36647_1_gram62_run0_eq : (box36647_1_gram61_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_1_gram62_run0 := by decide +kernel

theorem box36647_1_gram62_run : box36647_1_gram61_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_1_gram62_run0 :=
  box36647_1_gram62_run0_eq

def box36647_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram62_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
def box36647_1_gram62_left : Option (Grid 11) := box36647_1_gram62_leftRows.map Grid.ofRows
theorem box36647_1_gram62_left_eq : splitChild? row36647Orientation.signs box36647_1_gram62_run0 0 0 5 6 (143241407212878) false = box36647_1_gram62_left := by decide +kernel

def box36647_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram62_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
def box36647_1_gram62_right : Option (Grid 11) := box36647_1_gram62_rightRows.map Grid.ofRows
theorem box36647_1_gram62_right_eq : splitChild? row36647Orientation.signs box36647_1_gram62_run0 0 0 5 6 (143241407212878) true = box36647_1_gram62_right := by decide +kernel

def box36647_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram62_right.bind (run row36647Orientation.signs 4 0x5062927676526052))).map Grid.toRows)
def box36647_1_gram82_run0 : Option (Grid 11) := box36647_1_gram82_run0Rows.map Grid.ofRows
theorem box36647_1_gram82_run0_eq : (box36647_1_gram62_right.bind (run row36647Orientation.signs 4 0x5062927676526052)) = box36647_1_gram82_run0 := by decide +kernel

theorem box36647_1_gram82_run : box36647_1_gram62_right.bind (run row36647Orientation.signs 4 0x5062927676526052) = box36647_1_gram82_run0 :=
  box36647_1_gram82_run0_eq

def box36647_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram82_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
def box36647_1_gram82_left : Option (Grid 11) := box36647_1_gram82_leftRows.map Grid.ofRows
theorem box36647_1_gram82_left_eq : splitChild? row36647Orientation.signs box36647_1_gram82_run0 0 0 4 5 (13651265089218) false = box36647_1_gram82_left := by decide +kernel

def box36647_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram82_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
def box36647_1_gram82_right : Option (Grid 11) := box36647_1_gram82_rightRows.map Grid.ofRows
theorem box36647_1_gram82_right_eq : splitChild? row36647Orientation.signs box36647_1_gram82_run0 0 0 4 5 (13651265089218) true = box36647_1_gram82_right := by decide +kernel

theorem box36647_1_gram148_run : box36647_1_gram60_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram60_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram60_right

def box36647_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram60_right 0 0 4 6 (-143241407212878) false).map Grid.toRows)
def box36647_1_gram148_left : Option (Grid 11) := box36647_1_gram148_leftRows.map Grid.ofRows
theorem box36647_1_gram148_left_eq : splitChild? row36647Orientation.signs box36647_1_gram60_right 0 0 4 6 (-143241407212878) false = box36647_1_gram148_left := by decide +kernel

def box36647_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram60_right 0 0 4 6 (-143241407212878) true).map Grid.toRows)
def box36647_1_gram148_right : Option (Grid 11) := box36647_1_gram148_rightRows.map Grid.ofRows
theorem box36647_1_gram148_right_eq : splitChild? row36647Orientation.signs box36647_1_gram60_right 0 0 4 6 (-143241407212878) true = box36647_1_gram148_right := by decide +kernel

def box36647_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram148_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_1_gram149_run0 : Option (Grid 11) := box36647_1_gram149_run0Rows.map Grid.ofRows
theorem box36647_1_gram149_run0_eq : (box36647_1_gram148_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_1_gram149_run0 := by decide +kernel

theorem box36647_1_gram149_run : box36647_1_gram148_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_1_gram149_run0 :=
  box36647_1_gram149_run0_eq

def box36647_1_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram149_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
def box36647_1_gram149_left : Option (Grid 11) := box36647_1_gram149_leftRows.map Grid.ofRows
theorem box36647_1_gram149_left_eq : splitChild? row36647Orientation.signs box36647_1_gram149_run0 0 0 5 6 (143241407212878) false = box36647_1_gram149_left := by decide +kernel

def box36647_1_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram149_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
def box36647_1_gram149_right : Option (Grid 11) := box36647_1_gram149_rightRows.map Grid.ofRows
theorem box36647_1_gram149_right_eq : splitChild? row36647Orientation.signs box36647_1_gram149_run0 0 0 5 6 (143241407212878) true = box36647_1_gram149_right := by decide +kernel

def box36647_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_1_gram228_run0 : Option (Grid 11) := box36647_1_gram228_run0Rows.map Grid.ofRows
theorem box36647_1_gram228_run0_eq : (box36647_1_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_1_gram228_run0 := by decide +kernel

theorem box36647_1_gram228_run : box36647_1_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_1_gram228_run0 :=
  box36647_1_gram228_run0_eq

def box36647_1_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_run0 0 0 4 6 (-91405350363414) false).map Grid.toRows)
def box36647_1_gram228_left : Option (Grid 11) := box36647_1_gram228_leftRows.map Grid.ofRows
theorem box36647_1_gram228_left_eq : splitChild? row36647Orientation.signs box36647_1_gram228_run0 0 0 4 6 (-91405350363414) false = box36647_1_gram228_left := by decide +kernel

def box36647_1_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_run0 0 0 4 6 (-91405350363414) true).map Grid.toRows)
def box36647_1_gram228_right : Option (Grid 11) := box36647_1_gram228_rightRows.map Grid.ofRows
theorem box36647_1_gram228_right_eq : splitChild? row36647Orientation.signs box36647_1_gram228_run0 0 0 4 6 (-91405350363414) true = box36647_1_gram228_right := by decide +kernel

theorem box36647_1_gram229_run : box36647_1_gram228_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram228_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram228_left

def box36647_1_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_left 0 0 5 6 (91405350363414) false).map Grid.toRows)
def box36647_1_gram229_left : Option (Grid 11) := box36647_1_gram229_leftRows.map Grid.ofRows
theorem box36647_1_gram229_left_eq : splitChild? row36647Orientation.signs box36647_1_gram228_left 0 0 5 6 (91405350363414) false = box36647_1_gram229_left := by decide +kernel

def box36647_1_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_left 0 0 5 6 (91405350363414) true).map Grid.toRows)
def box36647_1_gram229_right : Option (Grid 11) := box36647_1_gram229_rightRows.map Grid.ofRows
theorem box36647_1_gram229_right_eq : splitChild? row36647Orientation.signs box36647_1_gram228_left 0 0 5 6 (91405350363414) true = box36647_1_gram229_right := by decide +kernel

def box36647_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram229_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_1_gram230_run0 : Option (Grid 11) := box36647_1_gram230_run0Rows.map Grid.ofRows
theorem box36647_1_gram230_run0_eq : (box36647_1_gram229_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_1_gram230_run0 := by decide +kernel

theorem box36647_1_gram230_run : box36647_1_gram229_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_1_gram230_run0 :=
  box36647_1_gram230_run0_eq

def box36647_1_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram230_run0 0 0 4 5 (143241407212878) false).map Grid.toRows)
def box36647_1_gram230_left : Option (Grid 11) := box36647_1_gram230_leftRows.map Grid.ofRows
theorem box36647_1_gram230_left_eq : splitChild? row36647Orientation.signs box36647_1_gram230_run0 0 0 4 5 (143241407212878) false = box36647_1_gram230_left := by decide +kernel

def box36647_1_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram230_run0 0 0 4 5 (143241407212878) true).map Grid.toRows)
def box36647_1_gram230_right : Option (Grid 11) := box36647_1_gram230_rightRows.map Grid.ofRows
theorem box36647_1_gram230_right_eq : splitChild? row36647Orientation.signs box36647_1_gram230_run0 0 0 4 5 (143241407212878) true = box36647_1_gram230_right := by decide +kernel

theorem box36647_1_gram283_run : box36647_1_gram229_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram229_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram229_right

def box36647_1_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram229_right 0 0 4 5 (143241407212878) false).map Grid.toRows)
def box36647_1_gram283_left : Option (Grid 11) := box36647_1_gram283_leftRows.map Grid.ofRows
theorem box36647_1_gram283_left_eq : splitChild? row36647Orientation.signs box36647_1_gram229_right 0 0 4 5 (143241407212878) false = box36647_1_gram283_left := by decide +kernel

def box36647_1_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram229_right 0 0 4 5 (143241407212878) true).map Grid.toRows)
def box36647_1_gram283_right : Option (Grid 11) := box36647_1_gram283_rightRows.map Grid.ofRows
theorem box36647_1_gram283_right_eq : splitChild? row36647Orientation.signs box36647_1_gram229_right 0 0 4 5 (143241407212878) true = box36647_1_gram283_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
