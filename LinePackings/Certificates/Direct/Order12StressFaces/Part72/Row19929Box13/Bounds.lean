module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19929_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box19929_13_start : Option (Grid 12) := box19929_13_startRows.map Grid.ofRows
theorem box19929_13_start_eq : (some (angleStart row19929Pattern row19929Cuts (208959985835573, 209329421742506))) = box19929_13_start := by decide +kernel

def box19929_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_start.bind (run row19929Orientation.signs 32 0x2153a5322130321086b9b986a2b321532130321086b9a387b986a8b3a873b25321532130321086b9a387b986a8b321532130321021532130321086b963b8a897a387b265b0832153325175312130))).map Grid.toRows)
def box19929_13_gram0_run0 : Option (Grid 12) := box19929_13_gram0_run0Rows.map Grid.ofRows
theorem box19929_13_gram0_run0_eq : (box19929_13_start.bind (run row19929Orientation.signs 32 0x2153a5322130321086b9b986a2b321532130321086b9a387b986a8b3a873b25321532130321086b9a387b986a8b321532130321021532130321086b963b8a897a387b265b0832153325175312130)) = box19929_13_gram0_run0 := by decide +kernel

def box19929_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram0_run0.bind (run row19929Orientation.signs 7 0x2153a5322130321086b9b986a2b3))).map Grid.toRows)
def box19929_13_gram0_run32 : Option (Grid 12) := box19929_13_gram0_run32Rows.map Grid.ofRows
theorem box19929_13_gram0_run32_eq : (box19929_13_gram0_run0.bind (run row19929Orientation.signs 7 0x2153a5322130321086b9b986a2b3)) = box19929_13_gram0_run32 := by decide +kernel

theorem box19929_13_gram0_run : box19929_13_start.bind (run row19929Orientation.signs 39 0x2153a5322130321086b9b986a2b321532130321086b9a387b986a8b3a873b25321532130321086b9a387b986a8b321532130321021532130321086b963b8a897a387b265b0832153325175312130) = box19929_13_gram0_run32 :=
  run_from_eq row19929Orientation.signs 32 7 0x2153a5322130321086b9b986a2b321532130321086b9a387b986a8b3a873b25321532130321086b9a387b986a8b321532130321021532130321086b963b8a897a387b265b0832153325175312130 box19929_13_gram0_run0_eq (box19929_13_gram0_run32_eq)

def box19929_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram0_run32 0 0 0 10 (-60695497121192) false).map Grid.toRows)
def box19929_13_gram0_left : Option (Grid 12) := box19929_13_gram0_leftRows.map Grid.ofRows
theorem box19929_13_gram0_left_eq : splitChild? row19929Orientation.signs box19929_13_gram0_run32 0 0 0 10 (-60695497121192) false = box19929_13_gram0_left := by decide +kernel

def box19929_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram0_run32 0 0 0 10 (-60695497121192) true).map Grid.toRows)
def box19929_13_gram0_right : Option (Grid 12) := box19929_13_gram0_rightRows.map Grid.ofRows
theorem box19929_13_gram0_right_eq : splitChild? row19929Orientation.signs box19929_13_gram0_run32 0 0 0 10 (-60695497121192) true = box19929_13_gram0_right := by decide +kernel

def box19929_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram0_left.bind (run row19929Orientation.signs 32 0x3210a387a8732153615260323210a387a8b3a87321303210a387a8b3a873215363b221303210a387a873b253215321303210a387a8b3a873215365b221303210a387a8b3a873215321303210a387a873215321303210))).map Grid.toRows)
def box19929_13_gram1_run0 : Option (Grid 12) := box19929_13_gram1_run0Rows.map Grid.ofRows
theorem box19929_13_gram1_run0_eq : (box19929_13_gram0_left.bind (run row19929Orientation.signs 32 0x3210a387a8732153615260323210a387a8b3a87321303210a387a8b3a873215363b221303210a387a873b253215321303210a387a8b3a873215365b221303210a387a8b3a873215321303210a387a873215321303210)) = box19929_13_gram1_run0 := by decide +kernel

def box19929_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram1_run0.bind (run row19929Orientation.signs 11 0x3210a387a8732153615260323210a387a8b3a8732130))).map Grid.toRows)
def box19929_13_gram1_run32 : Option (Grid 12) := box19929_13_gram1_run32Rows.map Grid.ofRows
theorem box19929_13_gram1_run32_eq : (box19929_13_gram1_run0.bind (run row19929Orientation.signs 11 0x3210a387a8732153615260323210a387a8b3a8732130)) = box19929_13_gram1_run32 := by decide +kernel

theorem box19929_13_gram1_run : box19929_13_gram0_left.bind (run row19929Orientation.signs 43 0x3210a387a8732153615260323210a387a8b3a87321303210a387a8b3a873215363b221303210a387a873b253215321303210a387a8b3a873215365b221303210a387a8b3a873215321303210a387a873215321303210) = box19929_13_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0x3210a387a8732153615260323210a387a8b3a87321303210a387a8b3a873215363b221303210a387a873b253215321303210a387a8b3a873215365b221303210a387a8b3a873215321303210a387a873215321303210 box19929_13_gram1_run0_eq (box19929_13_gram1_run32_eq)

def box19929_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram1_run32 0 0 0 7 (130871705199757) false).map Grid.toRows)
def box19929_13_gram1_left : Option (Grid 12) := box19929_13_gram1_leftRows.map Grid.ofRows
theorem box19929_13_gram1_left_eq : splitChild? row19929Orientation.signs box19929_13_gram1_run32 0 0 0 7 (130871705199757) false = box19929_13_gram1_left := by decide +kernel

def box19929_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram1_run32 0 0 0 7 (130871705199757) true).map Grid.toRows)
def box19929_13_gram1_right : Option (Grid 12) := box19929_13_gram1_rightRows.map Grid.ofRows
theorem box19929_13_gram1_right_eq : splitChild? row19929Orientation.signs box19929_13_gram1_run32 0 0 0 7 (130871705199757) true = box19929_13_gram1_right := by decide +kernel

theorem box19929_13_gram3_run : box19929_13_gram1_right.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram1_right :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram1_right

def box19929_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram1_right 0 0 0 10 (-134004626997609) false).map Grid.toRows)
def box19929_13_gram3_left : Option (Grid 12) := box19929_13_gram3_leftRows.map Grid.ofRows
theorem box19929_13_gram3_left_eq : splitChild? row19929Orientation.signs box19929_13_gram1_right 0 0 0 10 (-134004626997609) false = box19929_13_gram3_left := by decide +kernel

def box19929_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram1_right 0 0 0 10 (-134004626997609) true).map Grid.toRows)
def box19929_13_gram3_right : Option (Grid 12) := box19929_13_gram3_rightRows.map Grid.ofRows
theorem box19929_13_gram3_right_eq : splitChild? row19929Orientation.signs box19929_13_gram1_right 0 0 0 10 (-134004626997609) true = box19929_13_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
