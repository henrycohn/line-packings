module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12109_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12109_15_start : Option (Grid 12) := box12109_15_startRows.map Grid.ofRows
theorem box12109_15_start_eq : (some (angleStart row12109Pattern row12109Cuts (209329421742506, 209698857649439))) = box12109_15_start := by decide +kernel

def box12109_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_start.bind (run row12109Orientation.signs 7 0x75b8a8976497a8b5917443714031))).map Grid.toRows)
def box12109_15_gram0_run0 : Option (Grid 12) := box12109_15_gram0_run0Rows.map Grid.ofRows
theorem box12109_15_gram0_run0_eq : (box12109_15_start.bind (run row12109Orientation.signs 7 0x75b8a8976497a8b5917443714031)) = box12109_15_gram0_run0 := by decide +kernel

theorem box12109_15_gram0_run : box12109_15_start.bind (run row12109Orientation.signs 7 0x75b8a8976497a8b5917443714031) = box12109_15_gram0_run0 :=
  box12109_15_gram0_run0_eq

def box12109_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram0_run0 0 0 2 8 (-119787614801521) false).map Grid.toRows)
def box12109_15_gram0_left : Option (Grid 12) := box12109_15_gram0_leftRows.map Grid.ofRows
theorem box12109_15_gram0_left_eq : splitChild? row12109Orientation.signs box12109_15_gram0_run0 0 0 2 8 (-119787614801521) false = box12109_15_gram0_left := by decide +kernel

def box12109_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram0_run0 0 0 2 8 (-119787614801521) true).map Grid.toRows)
def box12109_15_gram0_right : Option (Grid 12) := box12109_15_gram0_rightRows.map Grid.ofRows
theorem box12109_15_gram0_right_eq : splitChild? row12109Orientation.signs box12109_15_gram0_run0 0 0 2 8 (-119787614801521) true = box12109_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
