module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14457_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box14457_15_start : Option (Grid 12) := box14457_15_startRows.map Grid.ofRows
theorem box14457_15_start_eq : (some (angleStart row14457Pattern row14457Cuts (209329421742506, 209698857649439))) = box14457_15_start := by decide +kernel

def box14457_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_start.bind (run row14457Orientation.signs 2 0xb6974381))).map Grid.toRows)
def box14457_15_gram0_run0 : Option (Grid 12) := box14457_15_gram0_run0Rows.map Grid.ofRows
theorem box14457_15_gram0_run0_eq : (box14457_15_start.bind (run row14457Orientation.signs 2 0xb6974381)) = box14457_15_gram0_run0 := by decide +kernel

theorem box14457_15_gram0_run : box14457_15_start.bind (run row14457Orientation.signs 2 0xb6974381) = box14457_15_gram0_run0 :=
  box14457_15_gram0_run0_eq

def box14457_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram0_run0 0 0 4 7 (-103141253175654) false).map Grid.toRows)
def box14457_15_gram0_left : Option (Grid 12) := box14457_15_gram0_leftRows.map Grid.ofRows
theorem box14457_15_gram0_left_eq : splitChild? row14457Orientation.signs box14457_15_gram0_run0 0 0 4 7 (-103141253175654) false = box14457_15_gram0_left := by decide +kernel

def box14457_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram0_run0 0 0 4 7 (-103141253175654) true).map Grid.toRows)
def box14457_15_gram0_right : Option (Grid 12) := box14457_15_gram0_rightRows.map Grid.ofRows
theorem box14457_15_gram0_right_eq : splitChild? row14457Orientation.signs box14457_15_gram0_run0 0 0 4 7 (-103141253175654) true = box14457_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
