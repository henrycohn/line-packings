module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27785_4_start : Option (Grid 12) := box27785_4_startRows.map Grid.ofRows
theorem box27785_4_start_eq : (some (angleStart row27785Pattern row27785Cuts (205265626766245, 205635062673177))) = box27785_4_start := by decide +kernel

def box27785_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_start.bind (run row27785Orientation.signs 9 0xb27676b221303210b2767681827143902130))).map Grid.toRows)
def box27785_4_gram0_run0 : Option (Grid 12) := box27785_4_gram0_run0Rows.map Grid.ofRows
theorem box27785_4_gram0_run0_eq : (box27785_4_start.bind (run row27785Orientation.signs 9 0xb27676b221303210b2767681827143902130)) = box27785_4_gram0_run0 := by decide +kernel

theorem box27785_4_gram0_run : box27785_4_start.bind (run row27785Orientation.signs 9 0xb27676b221303210b2767681827143902130) = box27785_4_gram0_run0 :=
  box27785_4_gram0_run0_eq

def box27785_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram0_run0 0 0 4 8 (-106852271053338) false).map Grid.toRows)
def box27785_4_gram0_left : Option (Grid 12) := box27785_4_gram0_leftRows.map Grid.ofRows
theorem box27785_4_gram0_left_eq : splitChild? row27785Orientation.signs box27785_4_gram0_run0 0 0 4 8 (-106852271053338) false = box27785_4_gram0_left := by decide +kernel

def box27785_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram0_run0 0 0 4 8 (-106852271053338) true).map Grid.toRows)
def box27785_4_gram0_right : Option (Grid 12) := box27785_4_gram0_rightRows.map Grid.ofRows
theorem box27785_4_gram0_right_eq : splitChild? row27785Orientation.signs box27785_4_gram0_run0 0 0 4 8 (-106852271053338) true = box27785_4_gram0_right := by decide +kernel

theorem box27785_4_gram12_run : box27785_4_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_4_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_4_gram0_right

def box27785_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram0_right 0 0 3 4 (124692501956672) false).map Grid.toRows)
def box27785_4_gram12_left : Option (Grid 12) := box27785_4_gram12_leftRows.map Grid.ofRows
theorem box27785_4_gram12_left_eq : splitChild? row27785Orientation.signs box27785_4_gram0_right 0 0 3 4 (124692501956672) false = box27785_4_gram12_left := by decide +kernel

def box27785_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram0_right 0 0 3 4 (124692501956672) true).map Grid.toRows)
def box27785_4_gram12_right : Option (Grid 12) := box27785_4_gram12_rightRows.map Grid.ofRows
theorem box27785_4_gram12_right_eq : splitChild? row27785Orientation.signs box27785_4_gram0_right 0 0 3 4 (124692501956672) true = box27785_4_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
