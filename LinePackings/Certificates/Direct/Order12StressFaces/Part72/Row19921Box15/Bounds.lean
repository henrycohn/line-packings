module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19921_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box19921_15_start : Option (Grid 12) := box19921_15_startRows.map Grid.ofRows
theorem box19921_15_start_eq : (some (angleStart row19921Pattern row19921Cuts (209329421742506, 209698857649439))) = box19921_15_start := by decide +kernel

def box19921_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_start.bind (run row19921Orientation.signs 9 0x63b8b3a7a3b7b3a7b265b3a8a3b765b25471))).map Grid.toRows)
def box19921_15_gram0_run0 : Option (Grid 12) := box19921_15_gram0_run0Rows.map Grid.ofRows
theorem box19921_15_gram0_run0_eq : (box19921_15_start.bind (run row19921Orientation.signs 9 0x63b8b3a7a3b7b3a7b265b3a8a3b765b25471)) = box19921_15_gram0_run0 := by decide +kernel

theorem box19921_15_gram0_run : box19921_15_start.bind (run row19921Orientation.signs 9 0x63b8b3a7a3b7b3a7b265b3a8a3b765b25471) = box19921_15_gram0_run0 :=
  box19921_15_gram0_run0_eq

def box19921_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram0_run0 0 0 1 11 (115344141586572) false).map Grid.toRows)
def box19921_15_gram0_left : Option (Grid 12) := box19921_15_gram0_leftRows.map Grid.ofRows
theorem box19921_15_gram0_left_eq : splitChild? row19921Orientation.signs box19921_15_gram0_run0 0 0 1 11 (115344141586572) false = box19921_15_gram0_left := by decide +kernel

def box19921_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram0_run0 0 0 1 11 (115344141586572) true).map Grid.toRows)
def box19921_15_gram0_right : Option (Grid 12) := box19921_15_gram0_rightRows.map Grid.ofRows
theorem box19921_15_gram0_right_eq : splitChild? row19921Orientation.signs box19921_15_gram0_run0 0 0 1 11 (115344141586572) true = box19921_15_gram0_right := by decide +kernel

def box19921_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram0_left.bind (run row19921Orientation.signs 25 0x50212130321021536152a53242512130321021532130321021532130321021532130321021532130321061b5215321303210))).map Grid.toRows)
def box19921_15_gram1_run0 : Option (Grid 12) := box19921_15_gram1_run0Rows.map Grid.ofRows
theorem box19921_15_gram1_run0_eq : (box19921_15_gram0_left.bind (run row19921Orientation.signs 25 0x50212130321021536152a53242512130321021532130321021532130321021532130321021532130321061b5215321303210)) = box19921_15_gram1_run0 := by decide +kernel

theorem box19921_15_gram1_run : box19921_15_gram0_left.bind (run row19921Orientation.signs 25 0x50212130321021536152a53242512130321021532130321021532130321021532130321021532130321061b5215321303210) = box19921_15_gram1_run0 :=
  box19921_15_gram1_run0_eq

def box19921_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram1_run0 0 0 1 11 (72610256770087) false).map Grid.toRows)
def box19921_15_gram1_left : Option (Grid 12) := box19921_15_gram1_leftRows.map Grid.ofRows
theorem box19921_15_gram1_left_eq : splitChild? row19921Orientation.signs box19921_15_gram1_run0 0 0 1 11 (72610256770087) false = box19921_15_gram1_left := by decide +kernel

def box19921_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram1_run0 0 0 1 11 (72610256770087) true).map Grid.toRows)
def box19921_15_gram1_right : Option (Grid 12) := box19921_15_gram1_rightRows.map Grid.ofRows
theorem box19921_15_gram1_right_eq : splitChild? row19921Orientation.signs box19921_15_gram1_run0 0 0 1 11 (72610256770087) true = box19921_15_gram1_right := by decide +kernel

theorem box19921_15_gram3_run : box19921_15_gram1_right.bind (run row19921Orientation.signs 0 0x0) = box19921_15_gram1_right :=
  run_from_zero row19921Orientation.signs 0 box19921_15_gram1_right

def box19921_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram1_right 0 0 3 11 (-89383561642011) false).map Grid.toRows)
def box19921_15_gram3_left : Option (Grid 12) := box19921_15_gram3_leftRows.map Grid.ofRows
theorem box19921_15_gram3_left_eq : splitChild? row19921Orientation.signs box19921_15_gram1_right 0 0 3 11 (-89383561642011) false = box19921_15_gram3_left := by decide +kernel

def box19921_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram1_right 0 0 3 11 (-89383561642011) true).map Grid.toRows)
def box19921_15_gram3_right : Option (Grid 12) := box19921_15_gram3_rightRows.map Grid.ofRows
theorem box19921_15_gram3_right_eq : splitChild? row19921Orientation.signs box19921_15_gram1_right 0 0 3 11 (-89383561642011) true = box19921_15_gram3_right := by decide +kernel

def box19921_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram3_left.bind (run row19921Orientation.signs 10 0x63a8b3a787b3a5b3a3b7b3a7a3b7b3a772a3a3b7))).map Grid.toRows)
def box19921_15_gram4_run0 : Option (Grid 12) := box19921_15_gram4_run0Rows.map Grid.ofRows
theorem box19921_15_gram4_run0_eq : (box19921_15_gram3_left.bind (run row19921Orientation.signs 10 0x63a8b3a787b3a5b3a3b7b3a7a3b7b3a772a3a3b7)) = box19921_15_gram4_run0 := by decide +kernel

theorem box19921_15_gram4_run : box19921_15_gram3_left.bind (run row19921Orientation.signs 10 0x63a8b3a787b3a5b3a3b7b3a7a3b7b3a772a3a3b7) = box19921_15_gram4_run0 :=
  box19921_15_gram4_run0_eq

def box19921_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram4_run0 0 0 1 11 (93977199178329) false).map Grid.toRows)
def box19921_15_gram4_left : Option (Grid 12) := box19921_15_gram4_leftRows.map Grid.ofRows
theorem box19921_15_gram4_left_eq : splitChild? row19921Orientation.signs box19921_15_gram4_run0 0 0 1 11 (93977199178329) false = box19921_15_gram4_left := by decide +kernel

def box19921_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram4_run0 0 0 1 11 (93977199178329) true).map Grid.toRows)
def box19921_15_gram4_right : Option (Grid 12) := box19921_15_gram4_rightRows.map Grid.ofRows
theorem box19921_15_gram4_right_eq : splitChild? row19921Orientation.signs box19921_15_gram4_run0 0 0 1 11 (93977199178329) true = box19921_15_gram4_right := by decide +kernel

theorem box19921_15_gram18_run : box19921_15_gram4_right.bind (run row19921Orientation.signs 0 0x0) = box19921_15_gram4_right :=
  run_from_zero row19921Orientation.signs 0 box19921_15_gram4_right

def box19921_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram4_right 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box19921_15_gram18_left : Option (Grid 12) := box19921_15_gram18_leftRows.map Grid.ofRows
theorem box19921_15_gram18_left_eq : splitChild? row19921Orientation.signs box19921_15_gram4_right 0 0 1 11 (104660670382450) false = box19921_15_gram18_left := by decide +kernel

def box19921_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram4_right 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box19921_15_gram18_right : Option (Grid 12) := box19921_15_gram18_rightRows.map Grid.ofRows
theorem box19921_15_gram18_right_eq : splitChild? row19921Orientation.signs box19921_15_gram4_right 0 0 1 11 (104660670382450) true = box19921_15_gram18_right := by decide +kernel

def box19921_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram18_left.bind (run row19921Orientation.signs 2 0x70b8b051))).map Grid.toRows)
def box19921_15_gram19_run0 : Option (Grid 12) := box19921_15_gram19_run0Rows.map Grid.ofRows
theorem box19921_15_gram19_run0_eq : (box19921_15_gram18_left.bind (run row19921Orientation.signs 2 0x70b8b051)) = box19921_15_gram19_run0 := by decide +kernel

theorem box19921_15_gram19_run : box19921_15_gram18_left.bind (run row19921Orientation.signs 2 0x70b8b051) = box19921_15_gram19_run0 :=
  box19921_15_gram19_run0_eq

def box19921_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram19_run0 0 0 3 11 (-98569278431198) false).map Grid.toRows)
def box19921_15_gram19_left : Option (Grid 12) := box19921_15_gram19_leftRows.map Grid.ofRows
theorem box19921_15_gram19_left_eq : splitChild? row19921Orientation.signs box19921_15_gram19_run0 0 0 3 11 (-98569278431198) false = box19921_15_gram19_left := by decide +kernel

def box19921_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram19_run0 0 0 3 11 (-98569278431198) true).map Grid.toRows)
def box19921_15_gram19_right : Option (Grid 12) := box19921_15_gram19_rightRows.map Grid.ofRows
theorem box19921_15_gram19_right_eq : splitChild? row19921Orientation.signs box19921_15_gram19_run0 0 0 3 11 (-98569278431198) true = box19921_15_gram19_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
