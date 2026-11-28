module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30657_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30657_14_start : Option (Grid 12) := box30657_14_startRows.map Grid.ofRows
theorem box30657_14_start_eq : (some (angleStart row30657Pattern row30657Cuts (208959985835573, 209329421742506))) = box30657_14_start := by decide +kernel

def box30657_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_14_start.bind (run row30657Orientation.signs 6 0x84a7a4b782ba73a9a4b85396))).map Grid.toRows)
def box30657_14_gram0_run0 : Option (Grid 12) := box30657_14_gram0_run0Rows.map Grid.ofRows
theorem box30657_14_gram0_run0_eq : (box30657_14_start.bind (run row30657Orientation.signs 6 0x84a7a4b782ba73a9a4b85396)) = box30657_14_gram0_run0 := by decide +kernel

theorem box30657_14_gram0_run : box30657_14_start.bind (run row30657Orientation.signs 6 0x84a7a4b782ba73a9a4b85396) = box30657_14_gram0_run0 :=
  box30657_14_gram0_run0_eq

def box30657_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_14_gram0_run0 0 0 6 7 (80461204317853) false).map Grid.toRows)
def box30657_14_gram0_left : Option (Grid 12) := box30657_14_gram0_leftRows.map Grid.ofRows
theorem box30657_14_gram0_left_eq : splitChild? row30657Orientation.signs box30657_14_gram0_run0 0 0 6 7 (80461204317853) false = box30657_14_gram0_left := by decide +kernel

def box30657_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_14_gram0_run0 0 0 6 7 (80461204317853) true).map Grid.toRows)
def box30657_14_gram0_right : Option (Grid 12) := box30657_14_gram0_rightRows.map Grid.ofRows
theorem box30657_14_gram0_right_eq : splitChild? row30657Orientation.signs box30657_14_gram0_run0 0 0 6 7 (80461204317853) true = box30657_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
