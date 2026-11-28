module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27679_11_start : Option (Grid 12) := box27679_11_startRows.map Grid.ofRows
theorem box27679_11_start_eq : (some (angleStart row27679Pattern row27679Cuts (207851678114774, 208221114021707))) = box27679_11_start := by decide +kernel

def box27679_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_start.bind (run row27679Orientation.signs 10 0x2130321021303210b18475637163853121303210))).map Grid.toRows)
def box27679_11_gram0_run0 : Option (Grid 12) := box27679_11_gram0_run0Rows.map Grid.ofRows
theorem box27679_11_gram0_run0_eq : (box27679_11_start.bind (run row27679Orientation.signs 10 0x2130321021303210b18475637163853121303210)) = box27679_11_gram0_run0 := by decide +kernel

theorem box27679_11_gram0_run : box27679_11_start.bind (run row27679Orientation.signs 10 0x2130321021303210b18475637163853121303210) = box27679_11_gram0_run0 :=
  box27679_11_gram0_run0_eq

def box27679_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram0_run0 0 0 3 4 (126840235362682) false).map Grid.toRows)
def box27679_11_gram0_left : Option (Grid 12) := box27679_11_gram0_leftRows.map Grid.ofRows
theorem box27679_11_gram0_left_eq : splitChild? row27679Orientation.signs box27679_11_gram0_run0 0 0 3 4 (126840235362682) false = box27679_11_gram0_left := by decide +kernel

def box27679_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram0_run0 0 0 3 4 (126840235362682) true).map Grid.toRows)
def box27679_11_gram0_right : Option (Grid 12) := box27679_11_gram0_rightRows.map Grid.ofRows
theorem box27679_11_gram0_right_eq : splitChild? row27679Orientation.signs box27679_11_gram0_run0 0 0 3 4 (126840235362682) true = box27679_11_gram0_right := by decide +kernel

def box27679_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431))).map Grid.toRows)
def box27679_11_gram1_run0 : Option (Grid 12) := box27679_11_gram1_run0Rows.map Grid.ofRows
theorem box27679_11_gram1_run0_eq : (box27679_11_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431)) = box27679_11_gram1_run0 := by decide +kernel

theorem box27679_11_gram1_run : box27679_11_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431) = box27679_11_gram1_run0 :=
  box27679_11_gram1_run0_eq

def box27679_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram1_run0 0 0 1 7 (-98134611637603) false).map Grid.toRows)
def box27679_11_gram1_left : Option (Grid 12) := box27679_11_gram1_leftRows.map Grid.ofRows
theorem box27679_11_gram1_left_eq : splitChild? row27679Orientation.signs box27679_11_gram1_run0 0 0 1 7 (-98134611637603) false = box27679_11_gram1_left := by decide +kernel

def box27679_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram1_run0 0 0 1 7 (-98134611637603) true).map Grid.toRows)
def box27679_11_gram1_right : Option (Grid 12) := box27679_11_gram1_rightRows.map Grid.ofRows
theorem box27679_11_gram1_right_eq : splitChild? row27679Orientation.signs box27679_11_gram1_run0 0 0 1 7 (-98134611637603) true = box27679_11_gram1_right := by decide +kernel

theorem box27679_11_gram15_run : box27679_11_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram1_right

def box27679_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram1_right 0 0 1 7 (-61815291021351) false).map Grid.toRows)
def box27679_11_gram15_left : Option (Grid 12) := box27679_11_gram15_leftRows.map Grid.ofRows
theorem box27679_11_gram15_left_eq : splitChild? row27679Orientation.signs box27679_11_gram1_right 0 0 1 7 (-61815291021351) false = box27679_11_gram15_left := by decide +kernel

def box27679_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram1_right 0 0 1 7 (-61815291021351) true).map Grid.toRows)
def box27679_11_gram15_right : Option (Grid 12) := box27679_11_gram15_rightRows.map Grid.ofRows
theorem box27679_11_gram15_right_eq : splitChild? row27679Orientation.signs box27679_11_gram1_right 0 0 1 7 (-61815291021351) true = box27679_11_gram15_right := by decide +kernel

def box27679_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_11_gram52_run0 : Option (Grid 12) := box27679_11_gram52_run0Rows.map Grid.ofRows
theorem box27679_11_gram52_run0_eq : (box27679_11_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_11_gram52_run0 := by decide +kernel

theorem box27679_11_gram52_run : box27679_11_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_11_gram52_run0 :=
  box27679_11_gram52_run0_eq

def box27679_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram52_run0 0 0 1 7 (-98134611637603) false).map Grid.toRows)
def box27679_11_gram52_left : Option (Grid 12) := box27679_11_gram52_leftRows.map Grid.ofRows
theorem box27679_11_gram52_left_eq : splitChild? row27679Orientation.signs box27679_11_gram52_run0 0 0 1 7 (-98134611637603) false = box27679_11_gram52_left := by decide +kernel

def box27679_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram52_run0 0 0 1 7 (-98134611637603) true).map Grid.toRows)
def box27679_11_gram52_right : Option (Grid 12) := box27679_11_gram52_rightRows.map Grid.ofRows
theorem box27679_11_gram52_right_eq : splitChild? row27679Orientation.signs box27679_11_gram52_run0 0 0 1 7 (-98134611637603) true = box27679_11_gram52_right := by decide +kernel

def box27679_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram52_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_11_gram53_run0 : Option (Grid 12) := box27679_11_gram53_run0Rows.map Grid.ofRows
theorem box27679_11_gram53_run0_eq : (box27679_11_gram52_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_11_gram53_run0 := by decide +kernel

theorem box27679_11_gram53_run : box27679_11_gram52_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_11_gram53_run0 :=
  box27679_11_gram53_run0_eq

def box27679_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram53_run0 0 0 3 4 (165724656012436) false).map Grid.toRows)
def box27679_11_gram53_left : Option (Grid 12) := box27679_11_gram53_leftRows.map Grid.ofRows
theorem box27679_11_gram53_left_eq : splitChild? row27679Orientation.signs box27679_11_gram53_run0 0 0 3 4 (165724656012436) false = box27679_11_gram53_left := by decide +kernel

def box27679_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram53_run0 0 0 3 4 (165724656012436) true).map Grid.toRows)
def box27679_11_gram53_right : Option (Grid 12) := box27679_11_gram53_rightRows.map Grid.ofRows
theorem box27679_11_gram53_right_eq : splitChild? row27679Orientation.signs box27679_11_gram53_run0 0 0 3 4 (165724656012436) true = box27679_11_gram53_right := by decide +kernel

def box27679_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram53_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
def box27679_11_gram54_run0 : Option (Grid 12) := box27679_11_gram54_run0Rows.map Grid.ofRows
theorem box27679_11_gram54_run0_eq : (box27679_11_gram53_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_11_gram54_run0 := by decide +kernel

theorem box27679_11_gram54_run : box27679_11_gram53_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_11_gram54_run0 :=
  box27679_11_gram54_run0_eq

def box27679_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram54_run0 0 0 1 7 (-134453932253855) false).map Grid.toRows)
def box27679_11_gram54_left : Option (Grid 12) := box27679_11_gram54_leftRows.map Grid.ofRows
theorem box27679_11_gram54_left_eq : splitChild? row27679Orientation.signs box27679_11_gram54_run0 0 0 1 7 (-134453932253855) false = box27679_11_gram54_left := by decide +kernel

def box27679_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram54_run0 0 0 1 7 (-134453932253855) true).map Grid.toRows)
def box27679_11_gram54_right : Option (Grid 12) := box27679_11_gram54_rightRows.map Grid.ofRows
theorem box27679_11_gram54_right_eq : splitChild? row27679Orientation.signs box27679_11_gram54_run0 0 0 1 7 (-134453932253855) true = box27679_11_gram54_right := by decide +kernel

theorem box27679_11_gram56_run : box27679_11_gram54_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram54_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram54_right

def box27679_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram54_right 0 0 3 4 (146282445687559) false).map Grid.toRows)
def box27679_11_gram56_left : Option (Grid 12) := box27679_11_gram56_leftRows.map Grid.ofRows
theorem box27679_11_gram56_left_eq : splitChild? row27679Orientation.signs box27679_11_gram54_right 0 0 3 4 (146282445687559) false = box27679_11_gram56_left := by decide +kernel

def box27679_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram54_right 0 0 3 4 (146282445687559) true).map Grid.toRows)
def box27679_11_gram56_right : Option (Grid 12) := box27679_11_gram56_rightRows.map Grid.ofRows
theorem box27679_11_gram56_right_eq : splitChild? row27679Orientation.signs box27679_11_gram54_right 0 0 3 4 (146282445687559) true = box27679_11_gram56_right := by decide +kernel

def box27679_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram56_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_11_gram72_run0 : Option (Grid 12) := box27679_11_gram72_run0Rows.map Grid.ofRows
theorem box27679_11_gram72_run0_eq : (box27679_11_gram56_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_11_gram72_run0 := by decide +kernel

theorem box27679_11_gram72_run : box27679_11_gram56_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_11_gram72_run0 :=
  box27679_11_gram72_run0_eq

def box27679_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram72_run0 0 0 1 7 (-116294271945729) false).map Grid.toRows)
def box27679_11_gram72_left : Option (Grid 12) := box27679_11_gram72_leftRows.map Grid.ofRows
theorem box27679_11_gram72_left_eq : splitChild? row27679Orientation.signs box27679_11_gram72_run0 0 0 1 7 (-116294271945729) false = box27679_11_gram72_left := by decide +kernel

def box27679_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram72_run0 0 0 1 7 (-116294271945729) true).map Grid.toRows)
def box27679_11_gram72_right : Option (Grid 12) := box27679_11_gram72_rightRows.map Grid.ofRows
theorem box27679_11_gram72_right_eq : splitChild? row27679Orientation.signs box27679_11_gram72_run0 0 0 1 7 (-116294271945729) true = box27679_11_gram72_right := by decide +kernel

theorem box27679_11_gram82_run : box27679_11_gram72_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram72_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram72_right

def box27679_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram72_right 0 0 3 4 (156003550849997) false).map Grid.toRows)
def box27679_11_gram82_left : Option (Grid 12) := box27679_11_gram82_leftRows.map Grid.ofRows
theorem box27679_11_gram82_left_eq : splitChild? row27679Orientation.signs box27679_11_gram72_right 0 0 3 4 (156003550849997) false = box27679_11_gram82_left := by decide +kernel

def box27679_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram72_right 0 0 3 4 (156003550849997) true).map Grid.toRows)
def box27679_11_gram82_right : Option (Grid 12) := box27679_11_gram82_rightRows.map Grid.ofRows
theorem box27679_11_gram82_right_eq : splitChild? row27679Orientation.signs box27679_11_gram72_right 0 0 3 4 (156003550849997) true = box27679_11_gram82_right := by decide +kernel

def box27679_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram82_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_11_gram96_run0 : Option (Grid 12) := box27679_11_gram96_run0Rows.map Grid.ofRows
theorem box27679_11_gram96_run0_eq : (box27679_11_gram82_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_11_gram96_run0 := by decide +kernel

theorem box27679_11_gram96_run : box27679_11_gram82_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_11_gram96_run0 :=
  box27679_11_gram96_run0_eq

def box27679_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram96_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
def box27679_11_gram96_left : Option (Grid 12) := box27679_11_gram96_leftRows.map Grid.ofRows
theorem box27679_11_gram96_left_eq : splitChild? row27679Orientation.signs box27679_11_gram96_run0 0 0 1 7 (-107214441791666) false = box27679_11_gram96_left := by decide +kernel

def box27679_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram96_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
def box27679_11_gram96_right : Option (Grid 12) := box27679_11_gram96_rightRows.map Grid.ofRows
theorem box27679_11_gram96_right_eq : splitChild? row27679Orientation.signs box27679_11_gram96_run0 0 0 1 7 (-107214441791666) true = box27679_11_gram96_right := by decide +kernel

theorem box27679_11_gram120_run : box27679_11_gram52_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram52_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram52_right

def box27679_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram52_right 0 0 3 4 (165724656012436) false).map Grid.toRows)
def box27679_11_gram120_left : Option (Grid 12) := box27679_11_gram120_leftRows.map Grid.ofRows
theorem box27679_11_gram120_left_eq : splitChild? row27679Orientation.signs box27679_11_gram52_right 0 0 3 4 (165724656012436) false = box27679_11_gram120_left := by decide +kernel

def box27679_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram52_right 0 0 3 4 (165724656012436) true).map Grid.toRows)
def box27679_11_gram120_right : Option (Grid 12) := box27679_11_gram120_rightRows.map Grid.ofRows
theorem box27679_11_gram120_right_eq : splitChild? row27679Orientation.signs box27679_11_gram52_right 0 0 3 4 (165724656012436) true = box27679_11_gram120_right := by decide +kernel

def box27679_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram120_left.bind (run row27679Orientation.signs 5 0xb1939140b08391434031))).map Grid.toRows)
def box27679_11_gram121_run0 : Option (Grid 12) := box27679_11_gram121_run0Rows.map Grid.ofRows
theorem box27679_11_gram121_run0_eq : (box27679_11_gram120_left.bind (run row27679Orientation.signs 5 0xb1939140b08391434031)) = box27679_11_gram121_run0 := by decide +kernel

theorem box27679_11_gram121_run : box27679_11_gram120_left.bind (run row27679Orientation.signs 5 0xb1939140b08391434031) = box27679_11_gram121_run0 :=
  box27679_11_gram121_run0_eq

def box27679_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram121_run0 0 0 1 7 (-61815291021351) false).map Grid.toRows)
def box27679_11_gram121_left : Option (Grid 12) := box27679_11_gram121_leftRows.map Grid.ofRows
theorem box27679_11_gram121_left_eq : splitChild? row27679Orientation.signs box27679_11_gram121_run0 0 0 1 7 (-61815291021351) false = box27679_11_gram121_left := by decide +kernel

def box27679_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram121_run0 0 0 1 7 (-61815291021351) true).map Grid.toRows)
def box27679_11_gram121_right : Option (Grid 12) := box27679_11_gram121_rightRows.map Grid.ofRows
theorem box27679_11_gram121_right_eq : splitChild? row27679Orientation.signs box27679_11_gram121_run0 0 0 1 7 (-61815291021351) true = box27679_11_gram121_right := by decide +kernel

theorem box27679_11_gram122_run : box27679_11_gram121_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram121_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram121_left

def box27679_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram121_left 0 0 3 4 (146282445687559) false).map Grid.toRows)
def box27679_11_gram122_left : Option (Grid 12) := box27679_11_gram122_leftRows.map Grid.ofRows
theorem box27679_11_gram122_left_eq : splitChild? row27679Orientation.signs box27679_11_gram121_left 0 0 3 4 (146282445687559) false = box27679_11_gram122_left := by decide +kernel

def box27679_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram121_left 0 0 3 4 (146282445687559) true).map Grid.toRows)
def box27679_11_gram122_right : Option (Grid 12) := box27679_11_gram122_rightRows.map Grid.ofRows
theorem box27679_11_gram122_right_eq : splitChild? row27679Orientation.signs box27679_11_gram121_left 0 0 3 4 (146282445687559) true = box27679_11_gram122_right := by decide +kernel

def box27679_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram122_left.bind (run row27679Orientation.signs 4 0xb193914364315431))).map Grid.toRows)
def box27679_11_gram123_run0 : Option (Grid 12) := box27679_11_gram123_run0Rows.map Grid.ofRows
theorem box27679_11_gram123_run0_eq : (box27679_11_gram122_left.bind (run row27679Orientation.signs 4 0xb193914364315431)) = box27679_11_gram123_run0 := by decide +kernel

theorem box27679_11_gram123_run : box27679_11_gram122_left.bind (run row27679Orientation.signs 4 0xb193914364315431) = box27679_11_gram123_run0 :=
  box27679_11_gram123_run0_eq

def box27679_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram123_run0 0 0 1 7 (-79974951329477) false).map Grid.toRows)
def box27679_11_gram123_left : Option (Grid 12) := box27679_11_gram123_leftRows.map Grid.ofRows
theorem box27679_11_gram123_left_eq : splitChild? row27679Orientation.signs box27679_11_gram123_run0 0 0 1 7 (-79974951329477) false = box27679_11_gram123_left := by decide +kernel

def box27679_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram123_run0 0 0 1 7 (-79974951329477) true).map Grid.toRows)
def box27679_11_gram123_right : Option (Grid 12) := box27679_11_gram123_rightRows.map Grid.ofRows
theorem box27679_11_gram123_right_eq : splitChild? row27679Orientation.signs box27679_11_gram123_run0 0 0 1 7 (-79974951329477) true = box27679_11_gram123_right := by decide +kernel

theorem box27679_11_gram124_run : box27679_11_gram123_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram123_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram123_left

def box27679_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram123_left 0 0 3 4 (136561340525120) false).map Grid.toRows)
def box27679_11_gram124_left : Option (Grid 12) := box27679_11_gram124_leftRows.map Grid.ofRows
theorem box27679_11_gram124_left_eq : splitChild? row27679Orientation.signs box27679_11_gram123_left 0 0 3 4 (136561340525120) false = box27679_11_gram124_left := by decide +kernel

def box27679_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram123_left 0 0 3 4 (136561340525120) true).map Grid.toRows)
def box27679_11_gram124_right : Option (Grid 12) := box27679_11_gram124_rightRows.map Grid.ofRows
theorem box27679_11_gram124_right_eq : splitChild? row27679Orientation.signs box27679_11_gram123_left 0 0 3 4 (136561340525120) true = box27679_11_gram124_right := by decide +kernel

def box27679_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram124_right.bind (run row27679Orientation.signs 3 0xb38491437341))).map Grid.toRows)
def box27679_11_gram134_run0 : Option (Grid 12) := box27679_11_gram134_run0Rows.map Grid.ofRows
theorem box27679_11_gram134_run0_eq : (box27679_11_gram124_right.bind (run row27679Orientation.signs 3 0xb38491437341)) = box27679_11_gram134_run0 := by decide +kernel

theorem box27679_11_gram134_run : box27679_11_gram124_right.bind (run row27679Orientation.signs 3 0xb38491437341) = box27679_11_gram134_run0 :=
  box27679_11_gram134_run0_eq

def box27679_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram134_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
def box27679_11_gram134_left : Option (Grid 12) := box27679_11_gram134_leftRows.map Grid.ofRows
theorem box27679_11_gram134_left_eq : splitChild? row27679Orientation.signs box27679_11_gram134_run0 0 0 1 7 (-89054781483540) false = box27679_11_gram134_left := by decide +kernel

def box27679_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram134_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
def box27679_11_gram134_right : Option (Grid 12) := box27679_11_gram134_rightRows.map Grid.ofRows
theorem box27679_11_gram134_right_eq : splitChild? row27679Orientation.signs box27679_11_gram134_run0 0 0 1 7 (-89054781483540) true = box27679_11_gram134_right := by decide +kernel

def box27679_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram123_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_11_gram149_run0 : Option (Grid 12) := box27679_11_gram149_run0Rows.map Grid.ofRows
theorem box27679_11_gram149_run0_eq : (box27679_11_gram123_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_11_gram149_run0 := by decide +kernel

theorem box27679_11_gram149_run : box27679_11_gram123_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_11_gram149_run0 :=
  box27679_11_gram149_run0_eq

def box27679_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram149_run0 0 0 3 4 (136561340525120) false).map Grid.toRows)
def box27679_11_gram149_left : Option (Grid 12) := box27679_11_gram149_leftRows.map Grid.ofRows
theorem box27679_11_gram149_left_eq : splitChild? row27679Orientation.signs box27679_11_gram149_run0 0 0 3 4 (136561340525120) false = box27679_11_gram149_left := by decide +kernel

def box27679_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram149_run0 0 0 3 4 (136561340525120) true).map Grid.toRows)
def box27679_11_gram149_right : Option (Grid 12) := box27679_11_gram149_rightRows.map Grid.ofRows
theorem box27679_11_gram149_right_eq : splitChild? row27679Orientation.signs box27679_11_gram149_run0 0 0 3 4 (136561340525120) true = box27679_11_gram149_right := by decide +kernel

def box27679_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram122_right.bind (run row27679Orientation.signs 3 0xb384b1939143))).map Grid.toRows)
def box27679_11_gram174_run0 : Option (Grid 12) := box27679_11_gram174_run0Rows.map Grid.ofRows
theorem box27679_11_gram174_run0_eq : (box27679_11_gram122_right.bind (run row27679Orientation.signs 3 0xb384b1939143)) = box27679_11_gram174_run0 := by decide +kernel

theorem box27679_11_gram174_run : box27679_11_gram122_right.bind (run row27679Orientation.signs 3 0xb384b1939143) = box27679_11_gram174_run0 :=
  box27679_11_gram174_run0_eq

def box27679_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram174_run0 0 0 1 7 (-79974951329477) false).map Grid.toRows)
def box27679_11_gram174_left : Option (Grid 12) := box27679_11_gram174_leftRows.map Grid.ofRows
theorem box27679_11_gram174_left_eq : splitChild? row27679Orientation.signs box27679_11_gram174_run0 0 0 1 7 (-79974951329477) false = box27679_11_gram174_left := by decide +kernel

def box27679_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram174_run0 0 0 1 7 (-79974951329477) true).map Grid.toRows)
def box27679_11_gram174_right : Option (Grid 12) := box27679_11_gram174_rightRows.map Grid.ofRows
theorem box27679_11_gram174_right_eq : splitChild? row27679Orientation.signs box27679_11_gram174_run0 0 0 1 7 (-79974951329477) true = box27679_11_gram174_right := by decide +kernel

theorem box27679_11_gram175_run : box27679_11_gram174_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram174_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram174_left

def box27679_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram174_left 0 0 3 4 (156003550849997) false).map Grid.toRows)
def box27679_11_gram175_left : Option (Grid 12) := box27679_11_gram175_leftRows.map Grid.ofRows
theorem box27679_11_gram175_left_eq : splitChild? row27679Orientation.signs box27679_11_gram174_left 0 0 3 4 (156003550849997) false = box27679_11_gram175_left := by decide +kernel

def box27679_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram174_left 0 0 3 4 (156003550849997) true).map Grid.toRows)
def box27679_11_gram175_right : Option (Grid 12) := box27679_11_gram175_rightRows.map Grid.ofRows
theorem box27679_11_gram175_right_eq : splitChild? row27679Orientation.signs box27679_11_gram174_left 0 0 3 4 (156003550849997) true = box27679_11_gram175_right := by decide +kernel

def box27679_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram121_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741))).map Grid.toRows)
def box27679_11_gram235_run0 : Option (Grid 12) := box27679_11_gram235_run0Rows.map Grid.ofRows
theorem box27679_11_gram235_run0_eq : (box27679_11_gram121_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741)) = box27679_11_gram235_run0 := by decide +kernel

theorem box27679_11_gram235_run : box27679_11_gram121_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741) = box27679_11_gram235_run0 :=
  box27679_11_gram235_run0_eq

def box27679_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram235_run0 0 0 3 4 (146282445687559) false).map Grid.toRows)
def box27679_11_gram235_left : Option (Grid 12) := box27679_11_gram235_leftRows.map Grid.ofRows
theorem box27679_11_gram235_left_eq : splitChild? row27679Orientation.signs box27679_11_gram235_run0 0 0 3 4 (146282445687559) false = box27679_11_gram235_left := by decide +kernel

def box27679_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram235_run0 0 0 3 4 (146282445687559) true).map Grid.toRows)
def box27679_11_gram235_right : Option (Grid 12) := box27679_11_gram235_rightRows.map Grid.ofRows
theorem box27679_11_gram235_right_eq : splitChild? row27679Orientation.signs box27679_11_gram235_run0 0 0 3 4 (146282445687559) true = box27679_11_gram235_right := by decide +kernel

def box27679_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram235_left.bind (run row27679Orientation.signs 3 0x914390434031))).map Grid.toRows)
def box27679_11_gram236_run0 : Option (Grid 12) := box27679_11_gram236_run0Rows.map Grid.ofRows
theorem box27679_11_gram236_run0_eq : (box27679_11_gram235_left.bind (run row27679Orientation.signs 3 0x914390434031)) = box27679_11_gram236_run0 := by decide +kernel

theorem box27679_11_gram236_run : box27679_11_gram235_left.bind (run row27679Orientation.signs 3 0x914390434031) = box27679_11_gram236_run0 :=
  box27679_11_gram236_run0_eq

def box27679_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram236_run0 0 0 1 7 (-43655630713225) false).map Grid.toRows)
def box27679_11_gram236_left : Option (Grid 12) := box27679_11_gram236_leftRows.map Grid.ofRows
theorem box27679_11_gram236_left_eq : splitChild? row27679Orientation.signs box27679_11_gram236_run0 0 0 1 7 (-43655630713225) false = box27679_11_gram236_left := by decide +kernel

def box27679_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram236_run0 0 0 1 7 (-43655630713225) true).map Grid.toRows)
def box27679_11_gram236_right : Option (Grid 12) := box27679_11_gram236_rightRows.map Grid.ofRows
theorem box27679_11_gram236_right_eq : splitChild? row27679Orientation.signs box27679_11_gram236_run0 0 0 1 7 (-43655630713225) true = box27679_11_gram236_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
