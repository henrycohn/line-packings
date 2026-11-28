module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26356_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box26356_14_start : Option (Grid 12) := box26356_14_startRows.map Grid.ofRows
theorem box26356_14_start_eq : (some (angleStart row26356Pattern row26356Cuts (208959985835573, 209329421742506))) = box26356_14_start := by decide +kernel

def box26356_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_start.bind (run row26356Orientation.signs 8 0x86b454935093b0439043546152618531))).map Grid.toRows)
def box26356_14_gram0_run0 : Option (Grid 12) := box26356_14_gram0_run0Rows.map Grid.ofRows
theorem box26356_14_gram0_run0_eq : (box26356_14_start.bind (run row26356Orientation.signs 8 0x86b454935093b0439043546152618531)) = box26356_14_gram0_run0 := by decide +kernel

theorem box26356_14_gram0_run : box26356_14_start.bind (run row26356Orientation.signs 8 0x86b454935093b0439043546152618531) = box26356_14_gram0_run0 :=
  box26356_14_gram0_run0_eq

def box26356_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram0_run0 0 0 0 7 (119053892000608) false).map Grid.toRows)
def box26356_14_gram0_left : Option (Grid 12) := box26356_14_gram0_leftRows.map Grid.ofRows
theorem box26356_14_gram0_left_eq : splitChild? row26356Orientation.signs box26356_14_gram0_run0 0 0 0 7 (119053892000608) false = box26356_14_gram0_left := by decide +kernel

def box26356_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram0_run0 0 0 0 7 (119053892000608) true).map Grid.toRows)
def box26356_14_gram0_right : Option (Grid 12) := box26356_14_gram0_rightRows.map Grid.ofRows
theorem box26356_14_gram0_right_eq : splitChild? row26356Orientation.signs box26356_14_gram0_run0 0 0 0 7 (119053892000608) true = box26356_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
