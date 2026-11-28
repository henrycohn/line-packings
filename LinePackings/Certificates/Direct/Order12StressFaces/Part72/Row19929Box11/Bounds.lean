module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19929_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box19929_11_start : Option (Grid 12) := box19929_11_startRows.map Grid.ofRows
theorem box19929_11_start_eq : (some (angleStart row19929Pattern row19929Cuts (208221114021707, 208590549928640))) = box19929_11_start := by decide +kernel

def box19929_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_start.bind (run row19929Orientation.signs 32 0xb253a532321086b9a387b986a8b3a2b3a873b25321532130321086b9a387b986a8b3a87321532130321086b963b8a387b265a8b3b08321533251753121303210))).map Grid.toRows)
def box19929_11_gram0_run0 : Option (Grid 12) := box19929_11_gram0_run0Rows.map Grid.ofRows
theorem box19929_11_gram0_run0_eq : (box19929_11_start.bind (run row19929Orientation.signs 32 0xb253a532321086b9a387b986a8b3a2b3a873b25321532130321086b9a387b986a8b3a87321532130321086b963b8a387b265a8b3b08321533251753121303210)) = box19929_11_gram0_run0 := by decide +kernel

theorem box19929_11_gram0_run : box19929_11_start.bind (run row19929Orientation.signs 32 0xb253a532321086b9a387b986a8b3a2b3a873b25321532130321086b9a387b986a8b3a87321532130321086b963b8a387b265a8b3b08321533251753121303210) = box19929_11_gram0_run0 :=
  box19929_11_gram0_run0_eq

def box19929_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram0_run0 0 0 0 10 (-65054385870260) false).map Grid.toRows)
def box19929_11_gram0_left : Option (Grid 12) := box19929_11_gram0_leftRows.map Grid.ofRows
theorem box19929_11_gram0_left_eq : splitChild? row19929Orientation.signs box19929_11_gram0_run0 0 0 0 10 (-65054385870260) false = box19929_11_gram0_left := by decide +kernel

def box19929_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram0_run0 0 0 0 10 (-65054385870260) true).map Grid.toRows)
def box19929_11_gram0_right : Option (Grid 12) := box19929_11_gram0_rightRows.map Grid.ofRows
theorem box19929_11_gram0_right_eq : splitChild? row19929Orientation.signs box19929_11_gram0_run0 0 0 0 10 (-65054385870260) true = box19929_11_gram0_right := by decide +kernel

def box19929_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3215321303210a387a873215361526032502121303210a387a8b3a873215365b263b22130))).map Grid.toRows)
def box19929_11_gram1_run0 : Option (Grid 12) := box19929_11_gram1_run0Rows.map Grid.ofRows
theorem box19929_11_gram1_run0_eq : (box19929_11_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3215321303210a387a873215361526032502121303210a387a8b3a873215365b263b22130)) = box19929_11_gram1_run0 := by decide +kernel

def box19929_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram1_run0.bind (run row19929Orientation.signs 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387))).map Grid.toRows)
def box19929_11_gram1_run32 : Option (Grid 12) := box19929_11_gram1_run32Rows.map Grid.ofRows
theorem box19929_11_gram1_run32_eq : (box19929_11_gram1_run0.bind (run row19929Orientation.signs 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387)) = box19929_11_gram1_run32 := by decide +kernel

theorem box19929_11_gram1_run : box19929_11_gram0_left.bind (run row19929Orientation.signs 53 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3215321303210a387a873215361526032502121303210a387a8b3a873215365b263b22130) = box19929_11_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 21 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3215321303210a387a873215361526032502121303210a387a8b3a873215365b263b22130 box19929_11_gram1_run0_eq (box19929_11_gram1_run32_eq)

def box19929_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram1_run32 0 0 0 7 (133024467027376) false).map Grid.toRows)
def box19929_11_gram1_left : Option (Grid 12) := box19929_11_gram1_leftRows.map Grid.ofRows
theorem box19929_11_gram1_left_eq : splitChild? row19929Orientation.signs box19929_11_gram1_run32 0 0 0 7 (133024467027376) false = box19929_11_gram1_left := by decide +kernel

def box19929_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram1_run32 0 0 0 7 (133024467027376) true).map Grid.toRows)
def box19929_11_gram1_right : Option (Grid 12) := box19929_11_gram1_rightRows.map Grid.ofRows
theorem box19929_11_gram1_right_eq : splitChild? row19929Orientation.signs box19929_11_gram1_run32 0 0 0 7 (133024467027376) true = box19929_11_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
