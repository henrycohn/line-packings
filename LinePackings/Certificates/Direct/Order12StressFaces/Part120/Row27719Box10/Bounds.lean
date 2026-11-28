module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27719_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27719_10_start : Option (Grid 12) := box27719_10_startRows.map Grid.ofRows
theorem box27719_10_start_eq : (some (angleStart row27719Pattern row27719Cuts (207482242207841, 207851678114774))) = box27719_10_start := by decide +kernel

def box27719_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_start.bind (run row27719Orientation.signs 4 0xba8663a5a953b041))).map Grid.toRows)
def box27719_10_gram0_run0 : Option (Grid 12) := box27719_10_gram0_run0Rows.map Grid.ofRows
theorem box27719_10_gram0_run0_eq : (box27719_10_start.bind (run row27719Orientation.signs 4 0xba8663a5a953b041)) = box27719_10_gram0_run0 := by decide +kernel

theorem box27719_10_gram0_run : box27719_10_start.bind (run row27719Orientation.signs 4 0xba8663a5a953b041) = box27719_10_gram0_run0 :=
  box27719_10_gram0_run0_eq

def box27719_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram0_run0 0 0 0 6 (116128698489512) false).map Grid.toRows)
def box27719_10_gram0_left : Option (Grid 12) := box27719_10_gram0_leftRows.map Grid.ofRows
theorem box27719_10_gram0_left_eq : splitChild? row27719Orientation.signs box27719_10_gram0_run0 0 0 0 6 (116128698489512) false = box27719_10_gram0_left := by decide +kernel

def box27719_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram0_run0 0 0 0 6 (116128698489512) true).map Grid.toRows)
def box27719_10_gram0_right : Option (Grid 12) := box27719_10_gram0_rightRows.map Grid.ofRows
theorem box27719_10_gram0_right_eq : splitChild? row27719Orientation.signs box27719_10_gram0_run0 0 0 0 6 (116128698489512) true = box27719_10_gram0_right := by decide +kernel

theorem box27719_10_gram8_run : box27719_10_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram0_right

def box27719_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram0_right 0 0 1 6 (118224929257558) false).map Grid.toRows)
def box27719_10_gram8_left : Option (Grid 12) := box27719_10_gram8_leftRows.map Grid.ofRows
theorem box27719_10_gram8_left_eq : splitChild? row27719Orientation.signs box27719_10_gram0_right 0 0 1 6 (118224929257558) false = box27719_10_gram8_left := by decide +kernel

def box27719_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram0_right 0 0 1 6 (118224929257558) true).map Grid.toRows)
def box27719_10_gram8_right : Option (Grid 12) := box27719_10_gram8_rightRows.map Grid.ofRows
theorem box27719_10_gram8_right_eq : splitChild? row27719Orientation.signs box27719_10_gram0_right 0 0 1 6 (118224929257558) true = box27719_10_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
