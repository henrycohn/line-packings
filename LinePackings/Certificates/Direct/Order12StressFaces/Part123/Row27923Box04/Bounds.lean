module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27923_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27923_4_start : Option (Grid 12) := box27923_4_startRows.map Grid.ofRows
theorem box27923_4_start_eq : (some (angleStart row27923Pattern row27923Cuts (205265626766245, 205635062673177))) = box27923_4_start := by decide +kernel

def box27923_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_start.bind (run row27923Orientation.signs 4 0x3210b152b0522150))).map Grid.toRows)
def box27923_4_gram0_run0 : Option (Grid 12) := box27923_4_gram0_run0Rows.map Grid.ofRows
theorem box27923_4_gram0_run0_eq : (box27923_4_start.bind (run row27923Orientation.signs 4 0x3210b152b0522150)) = box27923_4_gram0_run0 := by decide +kernel

theorem box27923_4_gram0_run : box27923_4_start.bind (run row27923Orientation.signs 4 0x3210b152b0522150) = box27923_4_gram0_run0 :=
  box27923_4_gram0_run0_eq

def box27923_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram0_run0 0 0 1 7 (-111770001300544) false).map Grid.toRows)
def box27923_4_gram0_left : Option (Grid 12) := box27923_4_gram0_leftRows.map Grid.ofRows
theorem box27923_4_gram0_left_eq : splitChild? row27923Orientation.signs box27923_4_gram0_run0 0 0 1 7 (-111770001300544) false = box27923_4_gram0_left := by decide +kernel

def box27923_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram0_run0 0 0 1 7 (-111770001300544) true).map Grid.toRows)
def box27923_4_gram0_right : Option (Grid 12) := box27923_4_gram0_rightRows.map Grid.ofRows
theorem box27923_4_gram0_right_eq : splitChild? row27923Orientation.signs box27923_4_gram0_run0 0 0 1 7 (-111770001300544) true = box27923_4_gram0_right := by decide +kernel

theorem box27923_4_gram2_run : box27923_4_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_4_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_4_gram0_right

def box27923_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram0_right 0 0 3 7 (114066519206825) false).map Grid.toRows)
def box27923_4_gram2_left : Option (Grid 12) := box27923_4_gram2_leftRows.map Grid.ofRows
theorem box27923_4_gram2_left_eq : splitChild? row27923Orientation.signs box27923_4_gram0_right 0 0 3 7 (114066519206825) false = box27923_4_gram2_left := by decide +kernel

def box27923_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_4_gram0_right 0 0 3 7 (114066519206825) true).map Grid.toRows)
def box27923_4_gram2_right : Option (Grid 12) := box27923_4_gram2_rightRows.map Grid.ofRows
theorem box27923_4_gram2_right_eq : splitChild? row27923Orientation.signs box27923_4_gram0_right 0 0 3 7 (114066519206825) true = box27923_4_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
