module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10569_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box10569_15_start : Option (Grid 12) := box10569_15_startRows.map Grid.ofRows
theorem box10569_15_start_eq : (some (angleStart row10569Pattern row10569Cuts (209329421742506, 209698857649439))) = box10569_15_start := by decide +kernel

def box10569_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_start.bind (run row10569Orientation.signs 14 0xa0412130321091a4a1742130321086bab4a8b3a8a19792a6a0832130))).map Grid.toRows)
def box10569_15_gram0_run0 : Option (Grid 12) := box10569_15_gram0_run0Rows.map Grid.ofRows
theorem box10569_15_gram0_run0_eq : (box10569_15_start.bind (run row10569Orientation.signs 14 0xa0412130321091a4a1742130321086bab4a8b3a8a19792a6a0832130)) = box10569_15_gram0_run0 := by decide +kernel

theorem box10569_15_gram0_run : box10569_15_start.bind (run row10569Orientation.signs 14 0xa0412130321091a4a1742130321086bab4a8b3a8a19792a6a0832130) = box10569_15_gram0_run0 :=
  box10569_15_gram0_run0_eq

def box10569_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram0_run0 0 0 4 11 (-115344141586572) false).map Grid.toRows)
def box10569_15_gram0_left : Option (Grid 12) := box10569_15_gram0_leftRows.map Grid.ofRows
theorem box10569_15_gram0_left_eq : splitChild? row10569Orientation.signs box10569_15_gram0_run0 0 0 4 11 (-115344141586572) false = box10569_15_gram0_left := by decide +kernel

def box10569_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram0_run0 0 0 4 11 (-115344141586572) true).map Grid.toRows)
def box10569_15_gram0_right : Option (Grid 12) := box10569_15_gram0_rightRows.map Grid.ofRows
theorem box10569_15_gram0_right_eq : splitChild? row10569Orientation.signs box10569_15_gram0_run0 0 0 4 11 (-115344141586572) true = box10569_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
