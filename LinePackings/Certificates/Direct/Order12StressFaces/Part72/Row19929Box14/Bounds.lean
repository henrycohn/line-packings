module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19929_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box19929_14_start : Option (Grid 12) := box19929_14_startRows.map Grid.ofRows
theorem box19929_14_start_eq : (some (angleStart row19929Pattern row19929Cuts (209329421742506, 209698857649439))) = box19929_14_start := by decide +kernel

def box19929_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_start.bind (run row19929Orientation.signs 32 0xa532321086b9a387a2b3a873b25321303210a387b986a8b3a87321533210a387a8b3a87321532130321086b9a387a8b321532130321063b8a897a387b265a8b3b0832153325121303210))).map Grid.toRows)
def box19929_14_gram0_run0 : Option (Grid 12) := box19929_14_gram0_run0Rows.map Grid.ofRows
theorem box19929_14_gram0_run0_eq : (box19929_14_start.bind (run row19929Orientation.signs 32 0xa532321086b9a387a2b3a873b25321303210a387b986a8b3a87321533210a387a8b3a87321532130321086b9a387a8b321532130321063b8a897a387b265a8b3b0832153325121303210)) = box19929_14_gram0_run0 := by decide +kernel

def box19929_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram0_run0.bind (run row19929Orientation.signs 5 0xa532321086b9a387a2b3))).map Grid.toRows)
def box19929_14_gram0_run32 : Option (Grid 12) := box19929_14_gram0_run32Rows.map Grid.ofRows
theorem box19929_14_gram0_run32_eq : (box19929_14_gram0_run0.bind (run row19929Orientation.signs 5 0xa532321086b9a387a2b3)) = box19929_14_gram0_run32 := by decide +kernel

theorem box19929_14_gram0_run : box19929_14_start.bind (run row19929Orientation.signs 37 0xa532321086b9a387a2b3a873b25321303210a387b986a8b3a87321533210a387a8b3a87321532130321086b9a387a8b321532130321063b8a897a387b265a8b3b0832153325121303210) = box19929_14_gram0_run32 :=
  run_from_eq row19929Orientation.signs 32 5 0xa532321086b9a387a2b3a873b25321303210a387b986a8b3a87321533210a387a8b3a87321532130321086b9a387a8b321532130321063b8a897a387b265a8b3b0832153325121303210 box19929_14_gram0_run0_eq (box19929_14_gram0_run32_eq)

def box19929_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram0_run32 0 0 0 10 (-58375877595635) false).map Grid.toRows)
def box19929_14_gram0_left : Option (Grid 12) := box19929_14_gram0_leftRows.map Grid.ofRows
theorem box19929_14_gram0_left_eq : splitChild? row19929Orientation.signs box19929_14_gram0_run32 0 0 0 10 (-58375877595635) false = box19929_14_gram0_left := by decide +kernel

def box19929_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram0_run32 0 0 0 10 (-58375877595635) true).map Grid.toRows)
def box19929_14_gram0_right : Option (Grid 12) := box19929_14_gram0_rightRows.map Grid.ofRows
theorem box19929_14_gram0_right_eq : splitChild? row19929Orientation.signs box19929_14_gram0_run32 0 0 0 10 (-58375877595635) true = box19929_14_gram0_right := by decide +kernel

def box19929_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram0_left.bind (run row19929Orientation.signs 26 0x6032a387a8b3a87363b261523210a387a8b3a873b253215321303210a387a873215365b221303210a387a8b32153213032102153))).map Grid.toRows)
def box19929_14_gram1_run0 : Option (Grid 12) := box19929_14_gram1_run0Rows.map Grid.ofRows
theorem box19929_14_gram1_run0_eq : (box19929_14_gram0_left.bind (run row19929Orientation.signs 26 0x6032a387a8b3a87363b261523210a387a8b3a873b253215321303210a387a873215365b221303210a387a8b32153213032102153)) = box19929_14_gram1_run0 := by decide +kernel

theorem box19929_14_gram1_run : box19929_14_gram0_left.bind (run row19929Orientation.signs 26 0x6032a387a8b3a87363b261523210a387a8b3a873b253215321303210a387a873215365b221303210a387a8b32153213032102153) = box19929_14_gram1_run0 :=
  box19929_14_gram1_run0_eq

def box19929_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram1_run0 0 0 0 7 (129709639605001) false).map Grid.toRows)
def box19929_14_gram1_left : Option (Grid 12) := box19929_14_gram1_leftRows.map Grid.ofRows
theorem box19929_14_gram1_left_eq : splitChild? row19929Orientation.signs box19929_14_gram1_run0 0 0 0 7 (129709639605001) false = box19929_14_gram1_left := by decide +kernel

def box19929_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram1_run0 0 0 0 7 (129709639605001) true).map Grid.toRows)
def box19929_14_gram1_right : Option (Grid 12) := box19929_14_gram1_rightRows.map Grid.ofRows
theorem box19929_14_gram1_right_eq : splitChild? row19929Orientation.signs box19929_14_gram1_run0 0 0 0 7 (129709639605001) true = box19929_14_gram1_right := by decide +kernel

theorem box19929_14_gram3_run : box19929_14_gram1_right.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram1_right :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram1_right

def box19929_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram1_right 0 0 0 10 (-132320365960538) false).map Grid.toRows)
def box19929_14_gram3_left : Option (Grid 12) := box19929_14_gram3_leftRows.map Grid.ofRows
theorem box19929_14_gram3_left_eq : splitChild? row19929Orientation.signs box19929_14_gram1_right 0 0 0 10 (-132320365960538) false = box19929_14_gram3_left := by decide +kernel

def box19929_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram1_right 0 0 0 10 (-132320365960538) true).map Grid.toRows)
def box19929_14_gram3_right : Option (Grid 12) := box19929_14_gram3_rightRows.map Grid.ofRows
theorem box19929_14_gram3_right_eq : splitChild? row19929Orientation.signs box19929_14_gram1_right 0 0 0 10 (-132320365960538) true = box19929_14_gram3_right := by decide +kernel

theorem box19929_14_gram11_run : box19929_14_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram3_right

def box19929_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram3_right 0 0 0 7 (169704248627220) false).map Grid.toRows)
def box19929_14_gram11_left : Option (Grid 12) := box19929_14_gram11_leftRows.map Grid.ofRows
theorem box19929_14_gram11_left_eq : splitChild? row19929Orientation.signs box19929_14_gram3_right 0 0 0 7 (169704248627220) false = box19929_14_gram11_left := by decide +kernel

def box19929_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram3_right 0 0 0 7 (169704248627220) true).map Grid.toRows)
def box19929_14_gram11_right : Option (Grid 12) := box19929_14_gram11_rightRows.map Grid.ofRows
theorem box19929_14_gram11_right_eq : splitChild? row19929Orientation.signs box19929_14_gram3_right 0 0 0 7 (169704248627220) true = box19929_14_gram11_right := by decide +kernel

theorem box19929_14_gram19_run : box19929_14_gram11_right.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram11_right :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram11_right

def box19929_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram11_right 0 0 0 10 (-95348121778087) false).map Grid.toRows)
def box19929_14_gram19_left : Option (Grid 12) := box19929_14_gram19_leftRows.map Grid.ofRows
theorem box19929_14_gram19_left_eq : splitChild? row19929Orientation.signs box19929_14_gram11_right 0 0 0 10 (-95348121778087) false = box19929_14_gram19_left := by decide +kernel

def box19929_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram11_right 0 0 0 10 (-95348121778087) true).map Grid.toRows)
def box19929_14_gram19_right : Option (Grid 12) := box19929_14_gram19_rightRows.map Grid.ofRows
theorem box19929_14_gram19_right_eq : splitChild? row19929Orientation.signs box19929_14_gram11_right 0 0 0 10 (-95348121778087) true = box19929_14_gram19_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
