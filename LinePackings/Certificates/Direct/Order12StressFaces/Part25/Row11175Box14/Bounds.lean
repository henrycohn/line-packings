module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11175_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11175_14_start : Option (Grid 12) := box11175_14_startRows.map Grid.ofRows
theorem box11175_14_start_eq : (some (angleStart row11175Pattern row11175Cuts (208959985835573, 209329421742506))) = box11175_14_start := by decide +kernel

def box11175_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_start.bind (run row11175Orientation.signs 5 0x82b5b28554ba74a97261))).map Grid.toRows)
def box11175_14_gram0_run0 : Option (Grid 12) := box11175_14_gram0_run0Rows.map Grid.ofRows
theorem box11175_14_gram0_run0_eq : (box11175_14_start.bind (run row11175Orientation.signs 5 0x82b5b28554ba74a97261)) = box11175_14_gram0_run0 := by decide +kernel

theorem box11175_14_gram0_run : box11175_14_start.bind (run row11175Orientation.signs 5 0x82b5b28554ba74a97261) = box11175_14_gram0_run0 :=
  box11175_14_gram0_run0_eq

def box11175_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram0_run0 0 0 3 6 (111162802764817) false).map Grid.toRows)
def box11175_14_gram0_left : Option (Grid 12) := box11175_14_gram0_leftRows.map Grid.ofRows
theorem box11175_14_gram0_left_eq : splitChild? row11175Orientation.signs box11175_14_gram0_run0 0 0 3 6 (111162802764817) false = box11175_14_gram0_left := by decide +kernel

def box11175_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram0_run0 0 0 3 6 (111162802764817) true).map Grid.toRows)
def box11175_14_gram0_right : Option (Grid 12) := box11175_14_gram0_rightRows.map Grid.ofRows
theorem box11175_14_gram0_right_eq : splitChild? row11175Orientation.signs box11175_14_gram0_run0 0 0 3 6 (111162802764817) true = box11175_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
