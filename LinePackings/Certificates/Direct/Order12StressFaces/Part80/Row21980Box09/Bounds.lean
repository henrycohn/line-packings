module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21980_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21980_9_start : Option (Grid 12) := box21980_9_startRows.map Grid.ofRows
theorem box21980_9_start_eq : (some (angleStart row21980Pattern row21980Cuts (208221114021707, 208590549928640))) = box21980_9_start := by decide +kernel

def box21980_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_start.bind (run row21980Orientation.signs 1 0x6185))).map Grid.toRows)
def box21980_9_gram0_run0 : Option (Grid 12) := box21980_9_gram0_run0Rows.map Grid.ofRows
theorem box21980_9_gram0_run0_eq : (box21980_9_start.bind (run row21980Orientation.signs 1 0x6185)) = box21980_9_gram0_run0 := by decide +kernel

theorem box21980_9_gram0_run : box21980_9_start.bind (run row21980Orientation.signs 1 0x6185) = box21980_9_gram0_run0 :=
  box21980_9_gram0_run0_eq

def box21980_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram0_run0 0 0 1 6 (-95905357529278) false).map Grid.toRows)
def box21980_9_gram0_left : Option (Grid 12) := box21980_9_gram0_leftRows.map Grid.ofRows
theorem box21980_9_gram0_left_eq : splitChild? row21980Orientation.signs box21980_9_gram0_run0 0 0 1 6 (-95905357529278) false = box21980_9_gram0_left := by decide +kernel

def box21980_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram0_run0 0 0 1 6 (-95905357529278) true).map Grid.toRows)
def box21980_9_gram0_right : Option (Grid 12) := box21980_9_gram0_rightRows.map Grid.ofRows
theorem box21980_9_gram0_right_eq : splitChild? row21980Orientation.signs box21980_9_gram0_run0 0 0 1 6 (-95905357529278) true = box21980_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
