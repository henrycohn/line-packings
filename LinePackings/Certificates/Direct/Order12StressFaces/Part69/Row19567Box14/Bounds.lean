module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19567_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box19567_14_start : Option (Grid 12) := box19567_14_startRows.map Grid.ofRows
theorem box19567_14_start_eq : (some (angleStart row19567Pattern row19567Cuts (208959985835573, 209329421742506))) = box19567_14_start := by decide +kernel

def box19567_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_start.bind (run row19567Orientation.signs 9 0x2130321091a4a1742153ba71635132512130))).map Grid.toRows)
def box19567_14_gram0_run0 : Option (Grid 12) := box19567_14_gram0_run0Rows.map Grid.ofRows
theorem box19567_14_gram0_run0_eq : (box19567_14_start.bind (run row19567Orientation.signs 9 0x2130321091a4a1742153ba71635132512130)) = box19567_14_gram0_run0 := by decide +kernel

theorem box19567_14_gram0_run : box19567_14_start.bind (run row19567Orientation.signs 9 0x2130321091a4a1742153ba71635132512130) = box19567_14_gram0_run0 :=
  box19567_14_gram0_run0_eq

def box19567_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram0_run0 0 0 3 9 (119053892000608) false).map Grid.toRows)
def box19567_14_gram0_left : Option (Grid 12) := box19567_14_gram0_leftRows.map Grid.ofRows
theorem box19567_14_gram0_left_eq : splitChild? row19567Orientation.signs box19567_14_gram0_run0 0 0 3 9 (119053892000608) false = box19567_14_gram0_left := by decide +kernel

def box19567_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram0_run0 0 0 3 9 (119053892000608) true).map Grid.toRows)
def box19567_14_gram0_right : Option (Grid 12) := box19567_14_gram0_rightRows.map Grid.ofRows
theorem box19567_14_gram0_right_eq : splitChild? row19567Orientation.signs box19567_14_gram0_run0 0 0 3 9 (119053892000608) true = box19567_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
