module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_22_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (207851678114774, 208036396068240)))).map Grid.toRows)
def box23860_22_start : Option (Grid 12) := box23860_22_startRows.map Grid.ofRows
theorem box23860_22_start_eq : (some (angleStart row23860Pattern row23860Cuts (207851678114774, 208036396068240))) = box23860_22_start := by decide +kernel

def box23860_22_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_start.bind (run row23860Orientation.signs 7 0x215321303210b185215321303210))).map Grid.toRows)
def box23860_22_gram0_run0 : Option (Grid 12) := box23860_22_gram0_run0Rows.map Grid.ofRows
theorem box23860_22_gram0_run0_eq : (box23860_22_start.bind (run row23860Orientation.signs 7 0x215321303210b185215321303210)) = box23860_22_gram0_run0 := by decide +kernel

theorem box23860_22_gram0_run : box23860_22_start.bind (run row23860Orientation.signs 7 0x215321303210b185215321303210) = box23860_22_gram0_run0 :=
  box23860_22_gram0_run0_eq

def box23860_22_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram0_run0 0 0 1 11 (114652567755691) false).map Grid.toRows)
def box23860_22_gram0_left : Option (Grid 12) := box23860_22_gram0_leftRows.map Grid.ofRows
theorem box23860_22_gram0_left_eq : splitChild? row23860Orientation.signs box23860_22_gram0_run0 0 0 1 11 (114652567755691) false = box23860_22_gram0_left := by decide +kernel

def box23860_22_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram0_run0 0 0 1 11 (114652567755691) true).map Grid.toRows)
def box23860_22_gram0_right : Option (Grid 12) := box23860_22_gram0_rightRows.map Grid.ofRows
theorem box23860_22_gram0_right_eq : splitChild? row23860Orientation.signs box23860_22_gram0_run0 0 0 1 11 (114652567755691) true = box23860_22_gram0_right := by decide +kernel

def box23860_22_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram0_left.bind (run row23860Orientation.signs 6 0x502121303210215321303210))).map Grid.toRows)
def box23860_22_gram1_run0 : Option (Grid 12) := box23860_22_gram1_run0Rows.map Grid.ofRows
theorem box23860_22_gram1_run0_eq : (box23860_22_gram0_left.bind (run row23860Orientation.signs 6 0x502121303210215321303210)) = box23860_22_gram1_run0 := by decide +kernel

theorem box23860_22_gram1_run : box23860_22_gram0_left.bind (run row23860Orientation.signs 6 0x502121303210215321303210) = box23860_22_gram1_run0 :=
  box23860_22_gram1_run0_eq

def box23860_22_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram1_run0 0 0 1 11 (70074269080394) false).map Grid.toRows)
def box23860_22_gram1_left : Option (Grid 12) := box23860_22_gram1_leftRows.map Grid.ofRows
theorem box23860_22_gram1_left_eq : splitChild? row23860Orientation.signs box23860_22_gram1_run0 0 0 1 11 (70074269080394) false = box23860_22_gram1_left := by decide +kernel

def box23860_22_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram1_run0 0 0 1 11 (70074269080394) true).map Grid.toRows)
def box23860_22_gram1_right : Option (Grid 12) := box23860_22_gram1_rightRows.map Grid.ofRows
theorem box23860_22_gram1_right_eq : splitChild? row23860Orientation.signs box23860_22_gram1_run0 0 0 1 11 (70074269080394) true = box23860_22_gram1_right := by decide +kernel

theorem box23860_22_gram3_run : box23860_22_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram1_right

def box23860_22_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram1_right 0 0 0 5 (167084703040170) false).map Grid.toRows)
def box23860_22_gram3_left : Option (Grid 12) := box23860_22_gram3_leftRows.map Grid.ofRows
theorem box23860_22_gram3_left_eq : splitChild? row23860Orientation.signs box23860_22_gram1_right 0 0 0 5 (167084703040170) false = box23860_22_gram3_left := by decide +kernel

def box23860_22_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram1_right 0 0 0 5 (167084703040170) true).map Grid.toRows)
def box23860_22_gram3_right : Option (Grid 12) := box23860_22_gram3_rightRows.map Grid.ofRows
theorem box23860_22_gram3_right_eq : splitChild? row23860Orientation.signs box23860_22_gram1_right 0 0 0 5 (167084703040170) true = box23860_22_gram3_right := by decide +kernel

theorem box23860_22_gram5_run : box23860_22_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram3_right

def box23860_22_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram3_right 0 0 1 11 (92363418418042) false).map Grid.toRows)
def box23860_22_gram5_left : Option (Grid 12) := box23860_22_gram5_leftRows.map Grid.ofRows
theorem box23860_22_gram5_left_eq : splitChild? row23860Orientation.signs box23860_22_gram3_right 0 0 1 11 (92363418418042) false = box23860_22_gram5_left := by decide +kernel

def box23860_22_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram3_right 0 0 1 11 (92363418418042) true).map Grid.toRows)
def box23860_22_gram5_right : Option (Grid 12) := box23860_22_gram5_rightRows.map Grid.ofRows
theorem box23860_22_gram5_right_eq : splitChild? row23860Orientation.signs box23860_22_gram3_right 0 0 1 11 (92363418418042) true = box23860_22_gram5_right := by decide +kernel

def box23860_22_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_22_gram6_run0 : Option (Grid 12) := box23860_22_gram6_run0Rows.map Grid.ofRows
theorem box23860_22_gram6_run0_eq : (box23860_22_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_22_gram6_run0 := by decide +kernel

theorem box23860_22_gram6_run : box23860_22_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_22_gram6_run0 :=
  box23860_22_gram6_run0_eq

def box23860_22_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram6_run0 0 0 0 5 (187560549554205) false).map Grid.toRows)
def box23860_22_gram6_left : Option (Grid 12) := box23860_22_gram6_leftRows.map Grid.ofRows
theorem box23860_22_gram6_left_eq : splitChild? row23860Orientation.signs box23860_22_gram6_run0 0 0 0 5 (187560549554205) false = box23860_22_gram6_left := by decide +kernel

def box23860_22_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram6_run0 0 0 0 5 (187560549554205) true).map Grid.toRows)
def box23860_22_gram6_right : Option (Grid 12) := box23860_22_gram6_rightRows.map Grid.ofRows
theorem box23860_22_gram6_right_eq : splitChild? row23860Orientation.signs box23860_22_gram6_run0 0 0 0 5 (187560549554205) true = box23860_22_gram6_right := by decide +kernel

theorem box23860_22_gram7_run : box23860_22_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram6_left

def box23860_22_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram6_left 0 0 1 11 (81218843749218) false).map Grid.toRows)
def box23860_22_gram7_left : Option (Grid 12) := box23860_22_gram7_leftRows.map Grid.ofRows
theorem box23860_22_gram7_left_eq : splitChild? row23860Orientation.signs box23860_22_gram6_left 0 0 1 11 (81218843749218) false = box23860_22_gram7_left := by decide +kernel

def box23860_22_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram6_left 0 0 1 11 (81218843749218) true).map Grid.toRows)
def box23860_22_gram7_right : Option (Grid 12) := box23860_22_gram7_rightRows.map Grid.ofRows
theorem box23860_22_gram7_right_eq : splitChild? row23860Orientation.signs box23860_22_gram6_left 0 0 1 11 (81218843749218) true = box23860_22_gram7_right := by decide +kernel

def box23860_22_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram6_right.bind (run row23860Orientation.signs 1 0x9530))).map Grid.toRows)
def box23860_22_gram30_run0 : Option (Grid 12) := box23860_22_gram30_run0Rows.map Grid.ofRows
theorem box23860_22_gram30_run0_eq : (box23860_22_gram6_right.bind (run row23860Orientation.signs 1 0x9530)) = box23860_22_gram30_run0 := by decide +kernel

theorem box23860_22_gram30_run : box23860_22_gram6_right.bind (run row23860Orientation.signs 1 0x9530) = box23860_22_gram30_run0 :=
  box23860_22_gram30_run0_eq

def box23860_22_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram30_run0 0 0 1 11 (81218843749218) false).map Grid.toRows)
def box23860_22_gram30_left : Option (Grid 12) := box23860_22_gram30_leftRows.map Grid.ofRows
theorem box23860_22_gram30_left_eq : splitChild? row23860Orientation.signs box23860_22_gram30_run0 0 0 1 11 (81218843749218) false = box23860_22_gram30_left := by decide +kernel

def box23860_22_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram30_run0 0 0 1 11 (81218843749218) true).map Grid.toRows)
def box23860_22_gram30_right : Option (Grid 12) := box23860_22_gram30_rightRows.map Grid.ofRows
theorem box23860_22_gram30_right_eq : splitChild? row23860Orientation.signs box23860_22_gram30_run0 0 0 1 11 (81218843749218) true = box23860_22_gram30_right := by decide +kernel

def box23860_22_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_22_gram57_run0 : Option (Grid 12) := box23860_22_gram57_run0Rows.map Grid.ofRows
theorem box23860_22_gram57_run0_eq : (box23860_22_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_22_gram57_run0 := by decide +kernel

theorem box23860_22_gram57_run : box23860_22_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_22_gram57_run0 :=
  box23860_22_gram57_run0_eq

def box23860_22_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram57_run0 0 0 0 5 (187560549554205) false).map Grid.toRows)
def box23860_22_gram57_left : Option (Grid 12) := box23860_22_gram57_leftRows.map Grid.ofRows
theorem box23860_22_gram57_left_eq : splitChild? row23860Orientation.signs box23860_22_gram57_run0 0 0 0 5 (187560549554205) false = box23860_22_gram57_left := by decide +kernel

def box23860_22_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram57_run0 0 0 0 5 (187560549554205) true).map Grid.toRows)
def box23860_22_gram57_right : Option (Grid 12) := box23860_22_gram57_rightRows.map Grid.ofRows
theorem box23860_22_gram57_right_eq : splitChild? row23860Orientation.signs box23860_22_gram57_run0 0 0 0 5 (187560549554205) true = box23860_22_gram57_right := by decide +kernel

theorem box23860_22_gram73_run : box23860_22_gram57_right.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram57_right :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram57_right

def box23860_22_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram57_right 0 0 1 11 (103507993086866) false).map Grid.toRows)
def box23860_22_gram73_left : Option (Grid 12) := box23860_22_gram73_leftRows.map Grid.ofRows
theorem box23860_22_gram73_left_eq : splitChild? row23860Orientation.signs box23860_22_gram57_right 0 0 1 11 (103507993086866) false = box23860_22_gram73_left := by decide +kernel

def box23860_22_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram57_right 0 0 1 11 (103507993086866) true).map Grid.toRows)
def box23860_22_gram73_right : Option (Grid 12) := box23860_22_gram73_rightRows.map Grid.ofRows
theorem box23860_22_gram73_right_eq : splitChild? row23860Orientation.signs box23860_22_gram57_right 0 0 1 11 (103507993086866) true = box23860_22_gram73_right := by decide +kernel

def box23860_22_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_22_gram96_run0 : Option (Grid 12) := box23860_22_gram96_run0Rows.map Grid.ofRows
theorem box23860_22_gram96_run0_eq : (box23860_22_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_22_gram96_run0 := by decide +kernel

theorem box23860_22_gram96_run : box23860_22_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_22_gram96_run0 :=
  box23860_22_gram96_run0_eq

def box23860_22_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram96_run0 0 0 1 11 (159230866430988) false).map Grid.toRows)
def box23860_22_gram96_left : Option (Grid 12) := box23860_22_gram96_leftRows.map Grid.ofRows
theorem box23860_22_gram96_left_eq : splitChild? row23860Orientation.signs box23860_22_gram96_run0 0 0 1 11 (159230866430988) false = box23860_22_gram96_left := by decide +kernel

def box23860_22_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram96_run0 0 0 1 11 (159230866430988) true).map Grid.toRows)
def box23860_22_gram96_right : Option (Grid 12) := box23860_22_gram96_rightRows.map Grid.ofRows
theorem box23860_22_gram96_right_eq : splitChild? row23860Orientation.signs box23860_22_gram96_run0 0 0 1 11 (159230866430988) true = box23860_22_gram96_right := by decide +kernel

theorem box23860_22_gram97_run : box23860_22_gram96_left.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram96_left :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram96_left

def box23860_22_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram96_left 0 0 0 5 (167084703040170) false).map Grid.toRows)
def box23860_22_gram97_left : Option (Grid 12) := box23860_22_gram97_leftRows.map Grid.ofRows
theorem box23860_22_gram97_left_eq : splitChild? row23860Orientation.signs box23860_22_gram96_left 0 0 0 5 (167084703040170) false = box23860_22_gram97_left := by decide +kernel

def box23860_22_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram96_left 0 0 0 5 (167084703040170) true).map Grid.toRows)
def box23860_22_gram97_right : Option (Grid 12) := box23860_22_gram97_rightRows.map Grid.ofRows
theorem box23860_22_gram97_right_eq : splitChild? row23860Orientation.signs box23860_22_gram96_left 0 0 0 5 (167084703040170) true = box23860_22_gram97_right := by decide +kernel

theorem box23860_22_gram99_run : box23860_22_gram97_right.bind (run row23860Orientation.signs 0 0x0) = box23860_22_gram97_right :=
  run_from_zero row23860Orientation.signs 0 box23860_22_gram97_right

def box23860_22_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram97_right 0 0 1 11 (136941717093339) false).map Grid.toRows)
def box23860_22_gram99_left : Option (Grid 12) := box23860_22_gram99_leftRows.map Grid.ofRows
theorem box23860_22_gram99_left_eq : splitChild? row23860Orientation.signs box23860_22_gram97_right 0 0 1 11 (136941717093339) false = box23860_22_gram99_left := by decide +kernel

def box23860_22_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram97_right 0 0 1 11 (136941717093339) true).map Grid.toRows)
def box23860_22_gram99_right : Option (Grid 12) := box23860_22_gram99_rightRows.map Grid.ofRows
theorem box23860_22_gram99_right_eq : splitChild? row23860Orientation.signs box23860_22_gram97_right 0 0 1 11 (136941717093339) true = box23860_22_gram99_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
