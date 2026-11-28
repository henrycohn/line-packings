module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19921_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box19921_10_start : Option (Grid 12) := box19921_10_startRows.map Grid.ofRows
theorem box19921_10_start_eq : (some (angleStart row19921Pattern row19921Cuts (207482242207841, 207851678114774))) = box19921_10_start := by decide +kernel

def box19921_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_start.bind (run row19921Orientation.signs 22 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a77051502121303210a3b7b3a7b26521534351425121303210b3a821535471))).map Grid.toRows)
def box19921_10_gram0_run0 : Option (Grid 12) := box19921_10_gram0_run0Rows.map Grid.ofRows
theorem box19921_10_gram0_run0_eq : (box19921_10_start.bind (run row19921Orientation.signs 22 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a77051502121303210a3b7b3a7b26521534351425121303210b3a821535471)) = box19921_10_gram0_run0 := by decide +kernel

theorem box19921_10_gram0_run : box19921_10_start.bind (run row19921Orientation.signs 22 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a77051502121303210a3b7b3a7b26521534351425121303210b3a821535471) = box19921_10_gram0_run0 :=
  box19921_10_gram0_run0_eq

def box19921_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram0_run0 0 0 1 11 (114797949425744) false).map Grid.toRows)
def box19921_10_gram0_left : Option (Grid 12) := box19921_10_gram0_leftRows.map Grid.ofRows
theorem box19921_10_gram0_left_eq : splitChild? row19921Orientation.signs box19921_10_gram0_run0 0 0 1 11 (114797949425744) false = box19921_10_gram0_left := by decide +kernel

def box19921_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram0_run0 0 0 1 11 (114797949425744) true).map Grid.toRows)
def box19921_10_gram0_right : Option (Grid 12) := box19921_10_gram0_rightRows.map Grid.ofRows
theorem box19921_10_gram0_right_eq : splitChild? row19921Orientation.signs box19921_10_gram0_run0 0 0 1 11 (114797949425744) true = box19921_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
