module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27688_9_start : Option (Grid 12) := box27688_9_startRows.map Grid.ofRows
theorem box27688_9_start_eq : (some (angleStart row27688Pattern row27688Cuts (207112806300908, 207482242207841))) = box27688_9_start := by decide +kernel

def box27688_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_start.bind (run row27688Orientation.signs 9 0x97b476b24351321073a8b27676b254812130))).map Grid.toRows)
def box27688_9_gram0_run0 : Option (Grid 12) := box27688_9_gram0_run0Rows.map Grid.ofRows
theorem box27688_9_gram0_run0_eq : (box27688_9_start.bind (run row27688Orientation.signs 9 0x97b476b24351321073a8b27676b254812130)) = box27688_9_gram0_run0 := by decide +kernel

theorem box27688_9_gram0_run : box27688_9_start.bind (run row27688Orientation.signs 9 0x97b476b24351321073a8b27676b254812130) = box27688_9_gram0_run0 :=
  box27688_9_gram0_run0_eq

def box27688_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram0_run0 0 0 1 7 (-114872357371954) false).map Grid.toRows)
def box27688_9_gram0_left : Option (Grid 12) := box27688_9_gram0_leftRows.map Grid.ofRows
theorem box27688_9_gram0_left_eq : splitChild? row27688Orientation.signs box27688_9_gram0_run0 0 0 1 7 (-114872357371954) false = box27688_9_gram0_left := by decide +kernel

def box27688_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram0_run0 0 0 1 7 (-114872357371954) true).map Grid.toRows)
def box27688_9_gram0_right : Option (Grid 12) := box27688_9_gram0_rightRows.map Grid.ofRows
theorem box27688_9_gram0_right_eq : splitChild? row27688Orientation.signs box27688_9_gram0_run0 0 0 1 7 (-114872357371954) true = box27688_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
