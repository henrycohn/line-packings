module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21113_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21113_9_start : Option (Grid 12) := box21113_9_startRows.map Grid.ofRows
theorem box21113_9_start_eq : (some (angleStart row21113Pattern row21113Cuts (208959985835573, 209329421742506))) = box21113_9_start := by decide +kernel

def box21113_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_9_start.bind (run row21113Orientation.signs 2 0x54206310))).map Grid.toRows)
def box21113_9_gram0_run0 : Option (Grid 12) := box21113_9_gram0_run0Rows.map Grid.ofRows
theorem box21113_9_gram0_run0_eq : (box21113_9_start.bind (run row21113Orientation.signs 2 0x54206310)) = box21113_9_gram0_run0 := by decide +kernel

theorem box21113_9_gram0_run : box21113_9_start.bind (run row21113Orientation.signs 2 0x54206310) = box21113_9_gram0_run0 :=
  box21113_9_gram0_run0_eq

def box21113_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram0_run0 0 0 1 2 (87414048031301) false).map Grid.toRows)
def box21113_9_gram0_left : Option (Grid 12) := box21113_9_gram0_leftRows.map Grid.ofRows
theorem box21113_9_gram0_left_eq : splitChild? row21113Orientation.signs box21113_9_gram0_run0 0 0 1 2 (87414048031301) false = box21113_9_gram0_left := by decide +kernel

def box21113_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_9_gram0_run0 0 0 1 2 (87414048031301) true).map Grid.toRows)
def box21113_9_gram0_right : Option (Grid 12) := box21113_9_gram0_rightRows.map Grid.ofRows
theorem box21113_9_gram0_right_eq : splitChild? row21113Orientation.signs box21113_9_gram0_run0 0 0 1 2 (87414048031301) true = box21113_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
