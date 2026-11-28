module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12117_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12117_14_start : Option (Grid 12) := box12117_14_startRows.map Grid.ofRows
theorem box12117_14_start_eq : (some (angleStart row12117Pattern row12117Cuts (208959985835573, 209329421742506))) = box12117_14_start := by decide +kernel

def box12117_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_start.bind (run row12117Orientation.signs 14 0x213032107083817374a687b321303210a7b8b3877496a96440315120))).map Grid.toRows)
def box12117_14_gram0_run0 : Option (Grid 12) := box12117_14_gram0_run0Rows.map Grid.ofRows
theorem box12117_14_gram0_run0_eq : (box12117_14_start.bind (run row12117Orientation.signs 14 0x213032107083817374a687b321303210a7b8b3877496a96440315120)) = box12117_14_gram0_run0 := by decide +kernel

theorem box12117_14_gram0_run : box12117_14_start.bind (run row12117Orientation.signs 14 0x213032107083817374a687b321303210a7b8b3877496a96440315120) = box12117_14_gram0_run0 :=
  box12117_14_gram0_run0_eq

def box12117_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram0_run0 0 0 5 9 (-115280204358798) false).map Grid.toRows)
def box12117_14_gram0_left : Option (Grid 12) := box12117_14_gram0_leftRows.map Grid.ofRows
theorem box12117_14_gram0_left_eq : splitChild? row12117Orientation.signs box12117_14_gram0_run0 0 0 5 9 (-115280204358798) false = box12117_14_gram0_left := by decide +kernel

def box12117_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram0_run0 0 0 5 9 (-115280204358798) true).map Grid.toRows)
def box12117_14_gram0_right : Option (Grid 12) := box12117_14_gram0_rightRows.map Grid.ofRows
theorem box12117_14_gram0_right_eq : splitChild? row12117Orientation.signs box12117_14_gram0_run0 0 0 5 9 (-115280204358798) true = box12117_14_gram0_right := by decide +kernel

theorem box12117_14_gram8_run : box12117_14_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram0_right

def box12117_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram0_right 0 0 5 11 (-115255590705930) false).map Grid.toRows)
def box12117_14_gram8_left : Option (Grid 12) := box12117_14_gram8_leftRows.map Grid.ofRows
theorem box12117_14_gram8_left_eq : splitChild? row12117Orientation.signs box12117_14_gram0_right 0 0 5 11 (-115255590705930) false = box12117_14_gram8_left := by decide +kernel

def box12117_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram0_right 0 0 5 11 (-115255590705930) true).map Grid.toRows)
def box12117_14_gram8_right : Option (Grid 12) := box12117_14_gram8_rightRows.map Grid.ofRows
theorem box12117_14_gram8_right_eq : splitChild? row12117Orientation.signs box12117_14_gram0_right 0 0 5 11 (-115255590705930) true = box12117_14_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
