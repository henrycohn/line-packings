module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box8141_10_start : Option (Grid 12) := box8141_10_startRows.map Grid.ofRows
theorem box8141_10_start_eq : (some (angleStart row8141Pattern row8141Cuts (207482242207841, 207851678114774))) = box8141_10_start := by decide +kernel

def box8141_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_start.bind (run row8141Orientation.signs 11 0xb398839785ba87b9a9b8b49872949674a17491425142))).map Grid.toRows)
def box8141_10_gram0_run0 : Option (Grid 12) := box8141_10_gram0_run0Rows.map Grid.ofRows
theorem box8141_10_gram0_run0_eq : (box8141_10_start.bind (run row8141Orientation.signs 11 0xb398839785ba87b9a9b8b49872949674a17491425142)) = box8141_10_gram0_run0 := by decide +kernel

theorem box8141_10_gram0_run : box8141_10_start.bind (run row8141Orientation.signs 11 0xb398839785ba87b9a9b8b49872949674a17491425142) = box8141_10_gram0_run0 :=
  box8141_10_gram0_run0_eq

def box8141_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram0_run0 0 0 1 9 (121399210674277) false).map Grid.toRows)
def box8141_10_gram0_left : Option (Grid 12) := box8141_10_gram0_leftRows.map Grid.ofRows
theorem box8141_10_gram0_left_eq : splitChild? row8141Orientation.signs box8141_10_gram0_run0 0 0 1 9 (121399210674277) false = box8141_10_gram0_left := by decide +kernel

def box8141_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram0_run0 0 0 1 9 (121399210674277) true).map Grid.toRows)
def box8141_10_gram0_right : Option (Grid 12) := box8141_10_gram0_rightRows.map Grid.ofRows
theorem box8141_10_gram0_right_eq : splitChild? row8141Orientation.signs box8141_10_gram0_run0 0 0 1 9 (121399210674277) true = box8141_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
