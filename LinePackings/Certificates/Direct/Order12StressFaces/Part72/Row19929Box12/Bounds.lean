module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19929_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box19929_12_start : Option (Grid 12) := box19929_12_startRows.map Grid.ofRows
theorem box19929_12_start_eq : (some (angleStart row19929Pattern row19929Cuts (208590549928640, 208959985835573))) = box19929_12_start := by decide +kernel

def box19929_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_start.bind (run row19929Orientation.signs 32 0x2153213032102153a5322130321086b9a387a8b3a2b3a873b253215321303210a387a8b3a87321532130321021532130321063b8a387b265a8b3b0832153325121303210))).map Grid.toRows)
def box19929_12_gram0_run0 : Option (Grid 12) := box19929_12_gram0_run0Rows.map Grid.ofRows
theorem box19929_12_gram0_run0_eq : (box19929_12_start.bind (run row19929Orientation.signs 32 0x2153213032102153a5322130321086b9a387a8b3a2b3a873b253215321303210a387a8b3a87321532130321021532130321063b8a387b265a8b3b0832153325121303210)) = box19929_12_gram0_run0 := by decide +kernel

def box19929_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram0_run0.bind (run row19929Orientation.signs 2 0x21532130))).map Grid.toRows)
def box19929_12_gram0_run32 : Option (Grid 12) := box19929_12_gram0_run32Rows.map Grid.ofRows
theorem box19929_12_gram0_run32_eq : (box19929_12_gram0_run0.bind (run row19929Orientation.signs 2 0x21532130)) = box19929_12_gram0_run32 := by decide +kernel

theorem box19929_12_gram0_run : box19929_12_start.bind (run row19929Orientation.signs 34 0x2153213032102153a5322130321086b9a387a8b3a2b3a873b253215321303210a387a8b3a87321532130321021532130321063b8a387b265a8b3b0832153325121303210) = box19929_12_gram0_run32 :=
  run_from_eq row19929Orientation.signs 32 2 0x2153213032102153a5322130321086b9a387a8b3a2b3a873b253215321303210a387a8b3a87321532130321021532130321063b8a387b265a8b3b0832153325121303210 box19929_12_gram0_run0_eq (box19929_12_gram0_run32_eq)

def box19929_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram0_run32 0 0 0 10 (-62919276313374) false).map Grid.toRows)
def box19929_12_gram0_left : Option (Grid 12) := box19929_12_gram0_leftRows.map Grid.ofRows
theorem box19929_12_gram0_left_eq : splitChild? row19929Orientation.signs box19929_12_gram0_run32 0 0 0 10 (-62919276313374) false = box19929_12_gram0_left := by decide +kernel

def box19929_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram0_run32 0 0 0 10 (-62919276313374) true).map Grid.toRows)
def box19929_12_gram0_right : Option (Grid 12) := box19929_12_gram0_rightRows.map Grid.ofRows
theorem box19929_12_gram0_right_eq : splitChild? row19929Orientation.signs box19929_12_gram0_run32 0 0 0 10 (-62919276313374) true = box19929_12_gram0_right := by decide +kernel

def box19929_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram0_left.bind (run row19929Orientation.signs 32 0x21303210a387a8b3a873b25321536152603221303210a387a8b3a873215365b221303210a387a8b3215363b2502121303210a387a873b253215321303210a387a8b3215321303210))).map Grid.toRows)
def box19929_12_gram1_run0 : Option (Grid 12) := box19929_12_gram1_run0Rows.map Grid.ofRows
theorem box19929_12_gram1_run0_eq : (box19929_12_gram0_left.bind (run row19929Orientation.signs 32 0x21303210a387a8b3a873b25321536152603221303210a387a8b3a873215365b221303210a387a8b3215363b2502121303210a387a873b253215321303210a387a8b3215321303210)) = box19929_12_gram1_run0 := by decide +kernel

def box19929_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram1_run0.bind (run row19929Orientation.signs 4 0x21303210a387a8b3))).map Grid.toRows)
def box19929_12_gram1_run32 : Option (Grid 12) := box19929_12_gram1_run32Rows.map Grid.ofRows
theorem box19929_12_gram1_run32_eq : (box19929_12_gram1_run0.bind (run row19929Orientation.signs 4 0x21303210a387a8b3)) = box19929_12_gram1_run32 := by decide +kernel

theorem box19929_12_gram1_run : box19929_12_gram0_left.bind (run row19929Orientation.signs 36 0x21303210a387a8b3a873b25321536152603221303210a387a8b3a873215365b221303210a387a8b3215363b2502121303210a387a873b253215321303210a387a8b3215321303210) = box19929_12_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 4 0x21303210a387a8b3a873b25321536152603221303210a387a8b3a873215365b221303210a387a8b3215363b2502121303210a387a873b253215321303210a387a8b3215321303210 box19929_12_gram1_run0_eq (box19929_12_gram1_run32_eq)

def box19929_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram1_run32 0 0 0 7 (131975134796098) false).map Grid.toRows)
def box19929_12_gram1_left : Option (Grid 12) := box19929_12_gram1_leftRows.map Grid.ofRows
theorem box19929_12_gram1_left_eq : splitChild? row19929Orientation.signs box19929_12_gram1_run32 0 0 0 7 (131975134796098) false = box19929_12_gram1_left := by decide +kernel

def box19929_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram1_run32 0 0 0 7 (131975134796098) true).map Grid.toRows)
def box19929_12_gram1_right : Option (Grid 12) := box19929_12_gram1_rightRows.map Grid.ofRows
theorem box19929_12_gram1_right_eq : splitChild? row19929Orientation.signs box19929_12_gram1_run32 0 0 0 7 (131975134796098) true = box19929_12_gram1_right := by decide +kernel

def box19929_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram1_right.bind (run row19929Orientation.signs 4 0xa5b3a387a8b3a873))).map Grid.toRows)
def box19929_12_gram3_run0 : Option (Grid 12) := box19929_12_gram3_run0Rows.map Grid.ofRows
theorem box19929_12_gram3_run0_eq : (box19929_12_gram1_right.bind (run row19929Orientation.signs 4 0xa5b3a387a8b3a873)) = box19929_12_gram3_run0 := by decide +kernel

theorem box19929_12_gram3_run : box19929_12_gram1_right.bind (run row19929Orientation.signs 4 0xa5b3a387a8b3a873) = box19929_12_gram3_run0 :=
  box19929_12_gram3_run0_eq

def box19929_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram3_run0 0 0 0 10 (-135646655983822) false).map Grid.toRows)
def box19929_12_gram3_left : Option (Grid 12) := box19929_12_gram3_leftRows.map Grid.ofRows
theorem box19929_12_gram3_left_eq : splitChild? row19929Orientation.signs box19929_12_gram3_run0 0 0 0 10 (-135646655983822) false = box19929_12_gram3_left := by decide +kernel

def box19929_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram3_run0 0 0 0 10 (-135646655983822) true).map Grid.toRows)
def box19929_12_gram3_right : Option (Grid 12) := box19929_12_gram3_rightRows.map Grid.ofRows
theorem box19929_12_gram3_right_eq : splitChild? row19929Orientation.signs box19929_12_gram3_run0 0 0 0 10 (-135646655983822) true = box19929_12_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
