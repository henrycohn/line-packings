module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11987_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11987_8_start : Option (Grid 12) := box11987_8_startRows.map Grid.ofRows
theorem box11987_8_start_eq : (some (angleStart row11987Pattern row11987Cuts (206743370393976, 207112806300908))) = box11987_8_start := by decide +kernel

def box11987_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_start.bind (run row11987Orientation.signs 3 0x2130b8a54031))).map Grid.toRows)
def box11987_8_gram0_run0 : Option (Grid 12) := box11987_8_gram0_run0Rows.map Grid.ofRows
theorem box11987_8_gram0_run0_eq : (box11987_8_start.bind (run row11987Orientation.signs 3 0x2130b8a54031)) = box11987_8_gram0_run0 := by decide +kernel

theorem box11987_8_gram0_run : box11987_8_start.bind (run row11987Orientation.signs 3 0x2130b8a54031) = box11987_8_gram0_run0 :=
  box11987_8_gram0_run0_eq

def box11987_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram0_run0 0 0 0 5 (113305408813951) false).map Grid.toRows)
def box11987_8_gram0_left : Option (Grid 12) := box11987_8_gram0_leftRows.map Grid.ofRows
theorem box11987_8_gram0_left_eq : splitChild? row11987Orientation.signs box11987_8_gram0_run0 0 0 0 5 (113305408813951) false = box11987_8_gram0_left := by decide +kernel

def box11987_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram0_run0 0 0 0 5 (113305408813951) true).map Grid.toRows)
def box11987_8_gram0_right : Option (Grid 12) := box11987_8_gram0_rightRows.map Grid.ofRows
theorem box11987_8_gram0_right_eq : splitChild? row11987Orientation.signs box11987_8_gram0_run0 0 0 0 5 (113305408813951) true = box11987_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
