module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12117_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12117_15_start : Option (Grid 12) := box12117_15_startRows.map Grid.ofRows
theorem box12117_15_start_eq : (some (angleStart row12117Pattern row12117Cuts (209329421742506, 209698857649439))) = box12117_15_start := by decide +kernel

def box12117_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_start.bind (run row12117Orientation.signs 16 0x81732130321074a687b3b17321303210a7b8b3877496a96487b3403121305120))).map Grid.toRows)
def box12117_15_gram0_run0 : Option (Grid 12) := box12117_15_gram0_run0Rows.map Grid.ofRows
theorem box12117_15_gram0_run0_eq : (box12117_15_start.bind (run row12117Orientation.signs 16 0x81732130321074a687b3b17321303210a7b8b3877496a96487b3403121305120)) = box12117_15_gram0_run0 := by decide +kernel

theorem box12117_15_gram0_run : box12117_15_start.bind (run row12117Orientation.signs 16 0x81732130321074a687b3b17321303210a7b8b3877496a96487b3403121305120) = box12117_15_gram0_run0 :=
  box12117_15_gram0_run0_eq

def box12117_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram0_run0 0 0 5 9 (-115344141586572) false).map Grid.toRows)
def box12117_15_gram0_left : Option (Grid 12) := box12117_15_gram0_leftRows.map Grid.ofRows
theorem box12117_15_gram0_left_eq : splitChild? row12117Orientation.signs box12117_15_gram0_run0 0 0 5 9 (-115344141586572) false = box12117_15_gram0_left := by decide +kernel

def box12117_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram0_run0 0 0 5 9 (-115344141586572) true).map Grid.toRows)
def box12117_15_gram0_right : Option (Grid 12) := box12117_15_gram0_rightRows.map Grid.ofRows
theorem box12117_15_gram0_right_eq : splitChild? row12117Orientation.signs box12117_15_gram0_run0 0 0 5 9 (-115344141586572) true = box12117_15_gram0_right := by decide +kernel

theorem box12117_15_gram10_run : box12117_15_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram0_right

def box12117_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram0_right 0 0 5 11 (-114833414896401) false).map Grid.toRows)
def box12117_15_gram10_left : Option (Grid 12) := box12117_15_gram10_leftRows.map Grid.ofRows
theorem box12117_15_gram10_left_eq : splitChild? row12117Orientation.signs box12117_15_gram0_right 0 0 5 11 (-114833414896401) false = box12117_15_gram10_left := by decide +kernel

def box12117_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram0_right 0 0 5 11 (-114833414896401) true).map Grid.toRows)
def box12117_15_gram10_right : Option (Grid 12) := box12117_15_gram10_rightRows.map Grid.ofRows
theorem box12117_15_gram10_right_eq : splitChild? row12117Orientation.signs box12117_15_gram0_right 0 0 5 11 (-114833414896401) true = box12117_15_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
