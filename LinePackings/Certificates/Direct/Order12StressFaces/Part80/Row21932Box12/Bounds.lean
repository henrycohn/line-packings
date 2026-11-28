module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21932_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21932Pattern row21932Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21932_12_start : Option (Grid 12) := box21932_12_startRows.map Grid.ofRows
theorem box21932_12_start_eq : (some (angleStart row21932Pattern row21932Cuts (208221114021707, 208590549928640))) = box21932_12_start := by decide +kernel

def box21932_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_start.bind (run row21932Orientation.signs 9 0x215321303210215353714371325185312130))).map Grid.toRows)
def box21932_12_gram0_run0 : Option (Grid 12) := box21932_12_gram0_run0Rows.map Grid.ofRows
theorem box21932_12_gram0_run0_eq : (box21932_12_start.bind (run row21932Orientation.signs 9 0x215321303210215353714371325185312130)) = box21932_12_gram0_run0 := by decide +kernel

theorem box21932_12_gram0_run : box21932_12_start.bind (run row21932Orientation.signs 9 0x215321303210215353714371325185312130) = box21932_12_gram0_run0 :=
  box21932_12_gram0_run0_eq

def box21932_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram0_run0 0 0 2 4 (-106500795348453) false).map Grid.toRows)
def box21932_12_gram0_left : Option (Grid 12) := box21932_12_gram0_leftRows.map Grid.ofRows
theorem box21932_12_gram0_left_eq : splitChild? row21932Orientation.signs box21932_12_gram0_run0 0 0 2 4 (-106500795348453) false = box21932_12_gram0_left := by decide +kernel

def box21932_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram0_run0 0 0 2 4 (-106500795348453) true).map Grid.toRows)
def box21932_12_gram0_right : Option (Grid 12) := box21932_12_gram0_rightRows.map Grid.ofRows
theorem box21932_12_gram0_right_eq : splitChild? row21932Orientation.signs box21932_12_gram0_run0 0 0 2 4 (-106500795348453) true = box21932_12_gram0_right := by decide +kernel

theorem box21932_12_gram12_run : box21932_12_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_12_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_12_gram0_right

def box21932_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram0_right 0 0 2 4 (-66544478416456) false).map Grid.toRows)
def box21932_12_gram12_left : Option (Grid 12) := box21932_12_gram12_leftRows.map Grid.ofRows
theorem box21932_12_gram12_left_eq : splitChild? row21932Orientation.signs box21932_12_gram0_right 0 0 2 4 (-66544478416456) false = box21932_12_gram12_left := by decide +kernel

def box21932_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram0_right 0 0 2 4 (-66544478416456) true).map Grid.toRows)
def box21932_12_gram12_right : Option (Grid 12) := box21932_12_gram12_rightRows.map Grid.ofRows
theorem box21932_12_gram12_right_eq : splitChild? row21932Orientation.signs box21932_12_gram0_right 0 0 2 4 (-66544478416456) true = box21932_12_gram12_right := by decide +kernel

theorem box21932_12_gram13_run : box21932_12_gram12_left.bind (run row21932Orientation.signs 0 0x0) = box21932_12_gram12_left :=
  run_from_zero row21932Orientation.signs 0 box21932_12_gram12_left

def box21932_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram12_left 0 0 1 2 (86088202525086) false).map Grid.toRows)
def box21932_12_gram13_left : Option (Grid 12) := box21932_12_gram13_leftRows.map Grid.ofRows
theorem box21932_12_gram13_left_eq : splitChild? row21932Orientation.signs box21932_12_gram12_left 0 0 1 2 (86088202525086) false = box21932_12_gram13_left := by decide +kernel

def box21932_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram12_left 0 0 1 2 (86088202525086) true).map Grid.toRows)
def box21932_12_gram13_right : Option (Grid 12) := box21932_12_gram13_rightRows.map Grid.ofRows
theorem box21932_12_gram13_right_eq : splitChild? row21932Orientation.signs box21932_12_gram12_left 0 0 1 2 (86088202525086) true = box21932_12_gram13_right := by decide +kernel

def box21932_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram13_left.bind (run row21932Orientation.signs 13 0x3210215353213210215332102153532132102153703232515321))).map Grid.toRows)
def box21932_12_gram14_run0 : Option (Grid 12) := box21932_12_gram14_run0Rows.map Grid.ofRows
theorem box21932_12_gram14_run0_eq : (box21932_12_gram13_left.bind (run row21932Orientation.signs 13 0x3210215353213210215332102153532132102153703232515321)) = box21932_12_gram14_run0 := by decide +kernel

theorem box21932_12_gram14_run : box21932_12_gram13_left.bind (run row21932Orientation.signs 13 0x3210215353213210215332102153532132102153703232515321) = box21932_12_gram14_run0 :=
  box21932_12_gram14_run0_eq

def box21932_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram14_run0 0 0 2 4 (-86522636882455) false).map Grid.toRows)
def box21932_12_gram14_left : Option (Grid 12) := box21932_12_gram14_leftRows.map Grid.ofRows
theorem box21932_12_gram14_left_eq : splitChild? row21932Orientation.signs box21932_12_gram14_run0 0 0 2 4 (-86522636882455) false = box21932_12_gram14_left := by decide +kernel

def box21932_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram14_run0 0 0 2 4 (-86522636882455) true).map Grid.toRows)
def box21932_12_gram14_right : Option (Grid 12) := box21932_12_gram14_rightRows.map Grid.ofRows
theorem box21932_12_gram14_right_eq : splitChild? row21932Orientation.signs box21932_12_gram14_run0 0 0 2 4 (-86522636882455) true = box21932_12_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
