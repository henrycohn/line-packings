module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box11986_10_start : Option (Grid 12) := box11986_10_startRows.map Grid.ofRows
theorem box11986_10_start_eq : (some (angleStart row11986Pattern row11986Cuts (207482242207841, 207851678114774))) = box11986_10_start := by decide +kernel

def box11986_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_start.bind (run row11986Orientation.signs 7 0x21303270b5a8a38551737053b072))).map Grid.toRows)
def box11986_10_gram0_run0 : Option (Grid 12) := box11986_10_gram0_run0Rows.map Grid.ofRows
theorem box11986_10_gram0_run0_eq : (box11986_10_start.bind (run row11986Orientation.signs 7 0x21303270b5a8a38551737053b072)) = box11986_10_gram0_run0 := by decide +kernel

theorem box11986_10_gram0_run : box11986_10_start.bind (run row11986Orientation.signs 7 0x21303270b5a8a38551737053b072) = box11986_10_gram0_run0 :=
  box11986_10_gram0_run0_eq

def box11986_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram0_run0 0 0 0 10 (62694921873517) false).map Grid.toRows)
def box11986_10_gram0_left : Option (Grid 12) := box11986_10_gram0_leftRows.map Grid.ofRows
theorem box11986_10_gram0_left_eq : splitChild? row11986Orientation.signs box11986_10_gram0_run0 0 0 0 10 (62694921873517) false = box11986_10_gram0_left := by decide +kernel

def box11986_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram0_run0 0 0 0 10 (62694921873517) true).map Grid.toRows)
def box11986_10_gram0_right : Option (Grid 12) := box11986_10_gram0_rightRows.map Grid.ofRows
theorem box11986_10_gram0_right_eq : splitChild? row11986Orientation.signs box11986_10_gram0_run0 0 0 0 10 (62694921873517) true = box11986_10_gram0_right := by decide +kernel

theorem box11986_10_gram6_run : box11986_10_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_10_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_10_gram0_right

def box11986_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram0_right 0 0 0 5 (103428245073392) false).map Grid.toRows)
def box11986_10_gram6_left : Option (Grid 12) := box11986_10_gram6_leftRows.map Grid.ofRows
theorem box11986_10_gram6_left_eq : splitChild? row11986Orientation.signs box11986_10_gram0_right 0 0 0 5 (103428245073392) false = box11986_10_gram6_left := by decide +kernel

def box11986_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram0_right 0 0 0 5 (103428245073392) true).map Grid.toRows)
def box11986_10_gram6_right : Option (Grid 12) := box11986_10_gram6_rightRows.map Grid.ofRows
theorem box11986_10_gram6_right_eq : splitChild? row11986Orientation.signs box11986_10_gram0_right 0 0 0 5 (103428245073392) true = box11986_10_gram6_right := by decide +kernel

def box11986_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram6_right.bind (run row11986Orientation.signs 2 0x50877053))).map Grid.toRows)
def box11986_10_gram16_run0 : Option (Grid 12) := box11986_10_gram16_run0Rows.map Grid.ofRows
theorem box11986_10_gram16_run0_eq : (box11986_10_gram6_right.bind (run row11986Orientation.signs 2 0x50877053)) = box11986_10_gram16_run0 := by decide +kernel

theorem box11986_10_gram16_run : box11986_10_gram6_right.bind (run row11986Orientation.signs 2 0x50877053) = box11986_10_gram16_run0 :=
  box11986_10_gram16_run0_eq

def box11986_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_run0 0 0 0 10 (135273299994145) false).map Grid.toRows)
def box11986_10_gram16_left : Option (Grid 12) := box11986_10_gram16_leftRows.map Grid.ofRows
theorem box11986_10_gram16_left_eq : splitChild? row11986Orientation.signs box11986_10_gram16_run0 0 0 0 10 (135273299994145) false = box11986_10_gram16_left := by decide +kernel

def box11986_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_run0 0 0 0 10 (135273299994145) true).map Grid.toRows)
def box11986_10_gram16_right : Option (Grid 12) := box11986_10_gram16_rightRows.map Grid.ofRows
theorem box11986_10_gram16_right_eq : splitChild? row11986Orientation.signs box11986_10_gram16_run0 0 0 0 10 (135273299994145) true = box11986_10_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
