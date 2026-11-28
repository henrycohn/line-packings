module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box28249_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box28249_14_start : Option (Grid 12) := box28249_14_startRows.map Grid.ofRows
theorem box28249_14_start_eq : (some (angleStart row28249Pattern row28249Cuts (208959985835573, 209329421742506))) = box28249_14_start := by decide +kernel

def box28249_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230))).map Grid.toRows)
def box28249_14_gram0_run0 : Option (Grid 12) := box28249_14_gram0_run0Rows.map Grid.ofRows
theorem box28249_14_gram0_run0_eq : (box28249_14_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230)) = box28249_14_gram0_run0 := by decide +kernel

theorem box28249_14_gram0_run : box28249_14_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230) = box28249_14_gram0_run0 :=
  box28249_14_gram0_run0_eq

def box28249_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram0_run0 0 0 0 10 (-80453173499403) false).map Grid.toRows)
def box28249_14_gram0_left : Option (Grid 12) := box28249_14_gram0_leftRows.map Grid.ofRows
theorem box28249_14_gram0_left_eq : splitChild? row28249Orientation.signs box28249_14_gram0_run0 0 0 0 10 (-80453173499403) false = box28249_14_gram0_left := by decide +kernel

def box28249_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram0_run0 0 0 0 10 (-80453173499403) true).map Grid.toRows)
def box28249_14_gram0_right : Option (Grid 12) := box28249_14_gram0_rightRows.map Grid.ofRows
theorem box28249_14_gram0_right_eq : splitChild? row28249Orientation.signs box28249_14_gram0_run0 0 0 0 10 (-80453173499403) true = box28249_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
