module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27696_9_start : Option (Grid 12) := box27696_9_startRows.map Grid.ofRows
theorem box27696_9_start_eq : (some (angleStart row27696Pattern row27696Cuts (207482242207841, 207851678114774))) = box27696_9_start := by decide +kernel

def box27696_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_start.bind (run row27696Orientation.signs 4 0x7395618385638531))).map Grid.toRows)
def box27696_9_gram0_run0 : Option (Grid 12) := box27696_9_gram0_run0Rows.map Grid.ofRows
theorem box27696_9_gram0_run0_eq : (box27696_9_start.bind (run row27696Orientation.signs 4 0x7395618385638531)) = box27696_9_gram0_run0 := by decide +kernel

theorem box27696_9_gram0_run : box27696_9_start.bind (run row27696Orientation.signs 4 0x7395618385638531) = box27696_9_gram0_run0 :=
  box27696_9_gram0_run0_eq

def box27696_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram0_run0 0 0 7 11 (-111547541549816) false).map Grid.toRows)
def box27696_9_gram0_left : Option (Grid 12) := box27696_9_gram0_leftRows.map Grid.ofRows
theorem box27696_9_gram0_left_eq : splitChild? row27696Orientation.signs box27696_9_gram0_run0 0 0 7 11 (-111547541549816) false = box27696_9_gram0_left := by decide +kernel

def box27696_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram0_run0 0 0 7 11 (-111547541549816) true).map Grid.toRows)
def box27696_9_gram0_right : Option (Grid 12) := box27696_9_gram0_rightRows.map Grid.ofRows
theorem box27696_9_gram0_right_eq : splitChild? row27696Orientation.signs box27696_9_gram0_run0 0 0 7 11 (-111547541549816) true = box27696_9_gram0_right := by decide +kernel

theorem box27696_9_gram2_run : box27696_9_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_9_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_9_gram0_right

def box27696_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram0_right 0 0 6 7 (98148889505491) false).map Grid.toRows)
def box27696_9_gram2_left : Option (Grid 12) := box27696_9_gram2_leftRows.map Grid.ofRows
theorem box27696_9_gram2_left_eq : splitChild? row27696Orientation.signs box27696_9_gram0_right 0 0 6 7 (98148889505491) false = box27696_9_gram2_left := by decide +kernel

def box27696_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram0_right 0 0 6 7 (98148889505491) true).map Grid.toRows)
def box27696_9_gram2_right : Option (Grid 12) := box27696_9_gram2_rightRows.map Grid.ofRows
theorem box27696_9_gram2_right_eq : splitChild? row27696Orientation.signs box27696_9_gram0_right 0 0 6 7 (98148889505491) true = box27696_9_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
