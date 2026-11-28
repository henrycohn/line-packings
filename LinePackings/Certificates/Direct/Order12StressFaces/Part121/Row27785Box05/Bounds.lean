module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27785_5_start : Option (Grid 12) := box27785_5_startRows.map Grid.ofRows
theorem box27785_5_start_eq : (some (angleStart row27785Pattern row27785Cuts (205635062673177, 206004498580110))) = box27785_5_start := by decide +kernel

def box27785_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_start.bind (run row27785Orientation.signs 10 0xb27676b23210b27676b221303210827143902130))).map Grid.toRows)
def box27785_5_gram0_run0 : Option (Grid 12) := box27785_5_gram0_run0Rows.map Grid.ofRows
theorem box27785_5_gram0_run0_eq : (box27785_5_start.bind (run row27785Orientation.signs 10 0xb27676b23210b27676b221303210827143902130)) = box27785_5_gram0_run0 := by decide +kernel

theorem box27785_5_gram0_run : box27785_5_start.bind (run row27785Orientation.signs 10 0xb27676b23210b27676b221303210827143902130) = box27785_5_gram0_run0 :=
  box27785_5_gram0_run0_eq

def box27785_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram0_run0 0 0 4 8 (-107125829417391) false).map Grid.toRows)
def box27785_5_gram0_left : Option (Grid 12) := box27785_5_gram0_leftRows.map Grid.ofRows
theorem box27785_5_gram0_left_eq : splitChild? row27785Orientation.signs box27785_5_gram0_run0 0 0 4 8 (-107125829417391) false = box27785_5_gram0_left := by decide +kernel

def box27785_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram0_run0 0 0 4 8 (-107125829417391) true).map Grid.toRows)
def box27785_5_gram0_right : Option (Grid 12) := box27785_5_gram0_rightRows.map Grid.ofRows
theorem box27785_5_gram0_right_eq : splitChild? row27785Orientation.signs box27785_5_gram0_run0 0 0 4 8 (-107125829417391) true = box27785_5_gram0_right := by decide +kernel

theorem box27785_5_gram10_run : box27785_5_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_5_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_5_gram0_right

def box27785_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram0_right 0 0 3 4 (125253412774622) false).map Grid.toRows)
def box27785_5_gram10_left : Option (Grid 12) := box27785_5_gram10_leftRows.map Grid.ofRows
theorem box27785_5_gram10_left_eq : splitChild? row27785Orientation.signs box27785_5_gram0_right 0 0 3 4 (125253412774622) false = box27785_5_gram10_left := by decide +kernel

def box27785_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram0_right 0 0 3 4 (125253412774622) true).map Grid.toRows)
def box27785_5_gram10_right : Option (Grid 12) := box27785_5_gram10_rightRows.map Grid.ofRows
theorem box27785_5_gram10_right_eq : splitChild? row27785Orientation.signs box27785_5_gram0_right 0 0 3 4 (125253412774622) true = box27785_5_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
