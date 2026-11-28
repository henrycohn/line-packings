module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30664_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30664_8_start : Option (Grid 12) := box30664_8_startRows.map Grid.ofRows
theorem box30664_8_start_eq : (some (angleStart row30664Pattern row30664Cuts (207851678114774, 208221114021707))) = box30664_8_start := by decide +kernel

def box30664_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_start.bind (run row30664Orientation.signs 8 0xb9a6a6b821947094a6b3409297424091))).map Grid.toRows)
def box30664_8_gram0_run0 : Option (Grid 12) := box30664_8_gram0_run0Rows.map Grid.ofRows
theorem box30664_8_gram0_run0_eq : (box30664_8_start.bind (run row30664Orientation.signs 8 0xb9a6a6b821947094a6b3409297424091)) = box30664_8_gram0_run0 := by decide +kernel

theorem box30664_8_gram0_run : box30664_8_start.bind (run row30664Orientation.signs 8 0xb9a6a6b821947094a6b3409297424091) = box30664_8_gram0_run0 :=
  box30664_8_gram0_run0_eq

def box30664_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_run0 0 0 6 7 (116858542213402) false).map Grid.toRows)
def box30664_8_gram0_left : Option (Grid 12) := box30664_8_gram0_leftRows.map Grid.ofRows
theorem box30664_8_gram0_left_eq : splitChild? row30664Orientation.signs box30664_8_gram0_run0 0 0 6 7 (116858542213402) false = box30664_8_gram0_left := by decide +kernel

def box30664_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_run0 0 0 6 7 (116858542213402) true).map Grid.toRows)
def box30664_8_gram0_right : Option (Grid 12) := box30664_8_gram0_rightRows.map Grid.ofRows
theorem box30664_8_gram0_right_eq : splitChild? row30664Orientation.signs box30664_8_gram0_run0 0 0 6 7 (116858542213402) true = box30664_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
