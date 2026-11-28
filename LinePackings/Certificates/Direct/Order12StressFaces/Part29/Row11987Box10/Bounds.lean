module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11987_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box11987_10_start : Option (Grid 12) := box11987_10_startRows.map Grid.ofRows
theorem box11987_10_start_eq : (some (angleStart row11987Pattern row11987Cuts (207482242207841, 207851678114774))) = box11987_10_start := by decide +kernel

def box11987_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_start.bind (run row11987Orientation.signs 2 0xb8a54031))).map Grid.toRows)
def box11987_10_gram0_run0 : Option (Grid 12) := box11987_10_gram0_run0Rows.map Grid.ofRows
theorem box11987_10_gram0_run0_eq : (box11987_10_start.bind (run row11987Orientation.signs 2 0xb8a54031)) = box11987_10_gram0_run0 := by decide +kernel

theorem box11987_10_gram0_run : box11987_10_start.bind (run row11987Orientation.signs 2 0xb8a54031) = box11987_10_gram0_run0 :=
  box11987_10_gram0_run0_eq

def box11987_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram0_run0 0 0 0 5 (113523452323222) false).map Grid.toRows)
def box11987_10_gram0_left : Option (Grid 12) := box11987_10_gram0_leftRows.map Grid.ofRows
theorem box11987_10_gram0_left_eq : splitChild? row11987Orientation.signs box11987_10_gram0_run0 0 0 0 5 (113523452323222) false = box11987_10_gram0_left := by decide +kernel

def box11987_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram0_run0 0 0 0 5 (113523452323222) true).map Grid.toRows)
def box11987_10_gram0_right : Option (Grid 12) := box11987_10_gram0_rightRows.map Grid.ofRows
theorem box11987_10_gram0_right_eq : splitChild? row11987Orientation.signs box11987_10_gram0_run0 0 0 0 5 (113523452323222) true = box11987_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
