module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27641_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27641_9_start : Option (Grid 12) := box27641_9_startRows.map Grid.ofRows
theorem box27641_9_start_eq : (some (angleStart row27641Pattern row27641Cuts (207112806300908, 207482242207841))) = box27641_9_start := by decide +kernel

def box27641_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_start.bind (run row27641Orientation.signs 3 0xa89791848531))).map Grid.toRows)
def box27641_9_gram0_run0 : Option (Grid 12) := box27641_9_gram0_run0Rows.map Grid.ofRows
theorem box27641_9_gram0_run0_eq : (box27641_9_start.bind (run row27641Orientation.signs 3 0xa89791848531)) = box27641_9_gram0_run0 := by decide +kernel

theorem box27641_9_gram0_run : box27641_9_start.bind (run row27641Orientation.signs 3 0xa89791848531) = box27641_9_gram0_run0 :=
  box27641_9_gram0_run0_eq

def box27641_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram0_run0 0 0 5 9 (-104439619001835) false).map Grid.toRows)
def box27641_9_gram0_left : Option (Grid 12) := box27641_9_gram0_leftRows.map Grid.ofRows
theorem box27641_9_gram0_left_eq : splitChild? row27641Orientation.signs box27641_9_gram0_run0 0 0 5 9 (-104439619001835) false = box27641_9_gram0_left := by decide +kernel

def box27641_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram0_run0 0 0 5 9 (-104439619001835) true).map Grid.toRows)
def box27641_9_gram0_right : Option (Grid 12) := box27641_9_gram0_rightRows.map Grid.ofRows
theorem box27641_9_gram0_right_eq : splitChild? row27641Orientation.signs box27641_9_gram0_run0 0 0 5 9 (-104439619001835) true = box27641_9_gram0_right := by decide +kernel

theorem box27641_9_gram8_run : box27641_9_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_9_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_9_gram0_right

def box27641_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram0_right 0 0 1 9 (129475738619135) false).map Grid.toRows)
def box27641_9_gram8_left : Option (Grid 12) := box27641_9_gram8_leftRows.map Grid.ofRows
theorem box27641_9_gram8_left_eq : splitChild? row27641Orientation.signs box27641_9_gram0_right 0 0 1 9 (129475738619135) false = box27641_9_gram8_left := by decide +kernel

def box27641_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram0_right 0 0 1 9 (129475738619135) true).map Grid.toRows)
def box27641_9_gram8_right : Option (Grid 12) := box27641_9_gram8_rightRows.map Grid.ofRows
theorem box27641_9_gram8_right_eq : splitChild? row27641Orientation.signs box27641_9_gram0_right 0 0 1 9 (129475738619135) true = box27641_9_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
