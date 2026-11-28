module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11132_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11132_12_start : Option (Grid 12) := box11132_12_startRows.map Grid.ofRows
theorem box11132_12_start_eq : (some (angleStart row11132Pattern row11132Cuts (208221114021707, 208590549928640))) = box11132_12_start := by decide +kernel

def box11132_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_start.bind (run row11132Orientation.signs 4 0x82a4b384a3423210))).map Grid.toRows)
def box11132_12_gram0_run0 : Option (Grid 12) := box11132_12_gram0_run0Rows.map Grid.ofRows
theorem box11132_12_gram0_run0_eq : (box11132_12_start.bind (run row11132Orientation.signs 4 0x82a4b384a3423210)) = box11132_12_gram0_run0 := by decide +kernel

theorem box11132_12_gram0_run : box11132_12_start.bind (run row11132Orientation.signs 4 0x82a4b384a3423210) = box11132_12_gram0_run0 :=
  box11132_12_gram0_run0_eq

def box11132_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram0_run0 0 0 4 7 (-129216384023914) false).map Grid.toRows)
def box11132_12_gram0_left : Option (Grid 12) := box11132_12_gram0_leftRows.map Grid.ofRows
theorem box11132_12_gram0_left_eq : splitChild? row11132Orientation.signs box11132_12_gram0_run0 0 0 4 7 (-129216384023914) false = box11132_12_gram0_left := by decide +kernel

def box11132_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram0_run0 0 0 4 7 (-129216384023914) true).map Grid.toRows)
def box11132_12_gram0_right : Option (Grid 12) := box11132_12_gram0_rightRows.map Grid.ofRows
theorem box11132_12_gram0_right_eq : splitChild? row11132Orientation.signs box11132_12_gram0_run0 0 0 4 7 (-129216384023914) true = box11132_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
