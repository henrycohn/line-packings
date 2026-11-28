module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27702_9_start : Option (Grid 12) := box27702_9_startRows.map Grid.ofRows
theorem box27702_9_start_eq : (some (angleStart row27702Pattern row27702Cuts (207112806300908, 207482242207841))) = box27702_9_start := by decide +kernel

def box27702_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_start.bind (run row27702Orientation.signs 15 0xb29692b6b29692b6b2962130321092b6b29692b6b296213092b6b386b041))).map Grid.toRows)
def box27702_9_gram0_run0 : Option (Grid 12) := box27702_9_gram0_run0Rows.map Grid.ofRows
theorem box27702_9_gram0_run0_eq : (box27702_9_start.bind (run row27702Orientation.signs 15 0xb29692b6b29692b6b2962130321092b6b29692b6b296213092b6b386b041)) = box27702_9_gram0_run0 := by decide +kernel

theorem box27702_9_gram0_run : box27702_9_start.bind (run row27702Orientation.signs 15 0xb29692b6b29692b6b2962130321092b6b29692b6b296213092b6b386b041) = box27702_9_gram0_run0 :=
  box27702_9_gram0_run0_eq

def box27702_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram0_run0 0 0 1 11 (106298422839242) false).map Grid.toRows)
def box27702_9_gram0_left : Option (Grid 12) := box27702_9_gram0_leftRows.map Grid.ofRows
theorem box27702_9_gram0_left_eq : splitChild? row27702Orientation.signs box27702_9_gram0_run0 0 0 1 11 (106298422839242) false = box27702_9_gram0_left := by decide +kernel

def box27702_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram0_run0 0 0 1 11 (106298422839242) true).map Grid.toRows)
def box27702_9_gram0_right : Option (Grid 12) := box27702_9_gram0_rightRows.map Grid.ofRows
theorem box27702_9_gram0_right_eq : splitChild? row27702Orientation.signs box27702_9_gram0_run0 0 0 1 11 (106298422839242) true = box27702_9_gram0_right := by decide +kernel

theorem box27702_9_gram1_run : box27702_9_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram0_left

def box27702_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram0_left 0 0 3 11 (-127510025313596) false).map Grid.toRows)
def box27702_9_gram1_left : Option (Grid 12) := box27702_9_gram1_leftRows.map Grid.ofRows
theorem box27702_9_gram1_left_eq : splitChild? row27702Orientation.signs box27702_9_gram0_left 0 0 3 11 (-127510025313596) false = box27702_9_gram1_left := by decide +kernel

def box27702_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram0_left 0 0 3 11 (-127510025313596) true).map Grid.toRows)
def box27702_9_gram1_right : Option (Grid 12) := box27702_9_gram1_rightRows.map Grid.ofRows
theorem box27702_9_gram1_right_eq : splitChild? row27702Orientation.signs box27702_9_gram0_left 0 0 3 11 (-127510025313596) true = box27702_9_gram1_right := by decide +kernel

def box27702_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram1_right.bind (run row27702Orientation.signs 1 0x43b9))).map Grid.toRows)
def box27702_9_gram37_run0 : Option (Grid 12) := box27702_9_gram37_run0Rows.map Grid.ofRows
theorem box27702_9_gram37_run0_eq : (box27702_9_gram1_right.bind (run row27702Orientation.signs 1 0x43b9)) = box27702_9_gram37_run0 := by decide +kernel

theorem box27702_9_gram37_run : box27702_9_gram1_right.bind (run row27702Orientation.signs 1 0x43b9) = box27702_9_gram37_run0 :=
  box27702_9_gram37_run0_eq

def box27702_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram37_run0 0 0 1 11 (64807914850578) false).map Grid.toRows)
def box27702_9_gram37_left : Option (Grid 12) := box27702_9_gram37_leftRows.map Grid.ofRows
theorem box27702_9_gram37_left_eq : splitChild? row27702Orientation.signs box27702_9_gram37_run0 0 0 1 11 (64807914850578) false = box27702_9_gram37_left := by decide +kernel

def box27702_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram37_run0 0 0 1 11 (64807914850578) true).map Grid.toRows)
def box27702_9_gram37_right : Option (Grid 12) := box27702_9_gram37_rightRows.map Grid.ofRows
theorem box27702_9_gram37_right_eq : splitChild? row27702Orientation.signs box27702_9_gram37_run0 0 0 1 11 (64807914850578) true = box27702_9_gram37_right := by decide +kernel

def box27702_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram37_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_9_gram51_run0 : Option (Grid 12) := box27702_9_gram51_run0Rows.map Grid.ofRows
theorem box27702_9_gram51_run0_eq : (box27702_9_gram37_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_9_gram51_run0 := by decide +kernel

theorem box27702_9_gram51_run : box27702_9_gram37_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_9_gram51_run0 :=
  box27702_9_gram51_run0_eq

def box27702_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram51_run0 0 0 3 11 (-87523916866473) false).map Grid.toRows)
def box27702_9_gram51_left : Option (Grid 12) := box27702_9_gram51_leftRows.map Grid.ofRows
theorem box27702_9_gram51_left_eq : splitChild? row27702Orientation.signs box27702_9_gram51_run0 0 0 3 11 (-87523916866473) false = box27702_9_gram51_left := by decide +kernel

def box27702_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram51_run0 0 0 3 11 (-87523916866473) true).map Grid.toRows)
def box27702_9_gram51_right : Option (Grid 12) := box27702_9_gram51_rightRows.map Grid.ofRows
theorem box27702_9_gram51_right_eq : splitChild? row27702Orientation.signs box27702_9_gram51_run0 0 0 3 11 (-87523916866473) true = box27702_9_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
