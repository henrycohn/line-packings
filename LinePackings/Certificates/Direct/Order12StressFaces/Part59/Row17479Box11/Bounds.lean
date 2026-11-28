module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17479_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box17479_11_start : Option (Grid 12) := box17479_11_startRows.map Grid.ofRows
theorem box17479_11_start_eq : (some (angleStart row17479Pattern row17479Cuts (207851678114774, 208221114021707))) = box17479_11_start := by decide +kernel

def box17479_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_11_start.bind (run row17479Orientation.signs 4 0x21303280a8754253))).map Grid.toRows)
def box17479_11_gram0_run0 : Option (Grid 12) := box17479_11_gram0_run0Rows.map Grid.ofRows
theorem box17479_11_gram0_run0_eq : (box17479_11_start.bind (run row17479Orientation.signs 4 0x21303280a8754253)) = box17479_11_gram0_run0 := by decide +kernel

theorem box17479_11_gram0_run : box17479_11_start.bind (run row17479Orientation.signs 4 0x21303280a8754253) = box17479_11_gram0_run0 :=
  box17479_11_gram0_run0_eq

def box17479_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_11_gram0_run0 0 0 1 5 (118922601472234) false).map Grid.toRows)
def box17479_11_gram0_left : Option (Grid 12) := box17479_11_gram0_leftRows.map Grid.ofRows
theorem box17479_11_gram0_left_eq : splitChild? row17479Orientation.signs box17479_11_gram0_run0 0 0 1 5 (118922601472234) false = box17479_11_gram0_left := by decide +kernel

def box17479_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_11_gram0_run0 0 0 1 5 (118922601472234) true).map Grid.toRows)
def box17479_11_gram0_right : Option (Grid 12) := box17479_11_gram0_rightRows.map Grid.ofRows
theorem box17479_11_gram0_right_eq : splitChild? row17479Orientation.signs box17479_11_gram0_run0 0 0 1 5 (118922601472234) true = box17479_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
