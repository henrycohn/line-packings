module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box14881_10_start : Option (Grid 12) := box14881_10_startRows.map Grid.ofRows
theorem box14881_10_start_eq : (some (angleStart row14881Pattern row14881Cuts (207482242207841, 207851678114774))) = box14881_10_start := by decide +kernel

def box14881_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_start.bind (run row14881Orientation.signs 13 0xb28582b5b2852130321082b5b285213032109480b097b0814081))).map Grid.toRows)
def box14881_10_gram0_run0 : Option (Grid 12) := box14881_10_gram0_run0Rows.map Grid.ofRows
theorem box14881_10_gram0_run0_eq : (box14881_10_start.bind (run row14881Orientation.signs 13 0xb28582b5b2852130321082b5b285213032109480b097b0814081)) = box14881_10_gram0_run0 := by decide +kernel

theorem box14881_10_gram0_run : box14881_10_start.bind (run row14881Orientation.signs 13 0xb28582b5b2852130321082b5b285213032109480b097b0814081) = box14881_10_gram0_run0 :=
  box14881_10_gram0_run0_eq

def box14881_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_run0 0 0 1 11 (102103824594105) false).map Grid.toRows)
def box14881_10_gram0_left : Option (Grid 12) := box14881_10_gram0_leftRows.map Grid.ofRows
theorem box14881_10_gram0_left_eq : splitChild? row14881Orientation.signs box14881_10_gram0_run0 0 0 1 11 (102103824594105) false = box14881_10_gram0_left := by decide +kernel

def box14881_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_run0 0 0 1 11 (102103824594105) true).map Grid.toRows)
def box14881_10_gram0_right : Option (Grid 12) := box14881_10_gram0_rightRows.map Grid.ofRows
theorem box14881_10_gram0_right_eq : splitChild? row14881Orientation.signs box14881_10_gram0_run0 0 0 1 11 (102103824594105) true = box14881_10_gram0_right := by decide +kernel

theorem box14881_10_gram14_run : box14881_10_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram0_right

def box14881_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_right 0 0 3 11 (-109250308299303) false).map Grid.toRows)
def box14881_10_gram14_left : Option (Grid 12) := box14881_10_gram14_leftRows.map Grid.ofRows
theorem box14881_10_gram14_left_eq : splitChild? row14881Orientation.signs box14881_10_gram0_right 0 0 3 11 (-109250308299303) false = box14881_10_gram14_left := by decide +kernel

def box14881_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_right 0 0 3 11 (-109250308299303) true).map Grid.toRows)
def box14881_10_gram14_right : Option (Grid 12) := box14881_10_gram14_rightRows.map Grid.ofRows
theorem box14881_10_gram14_right_eq : splitChild? row14881Orientation.signs box14881_10_gram0_right 0 0 3 11 (-109250308299303) true = box14881_10_gram14_right := by decide +kernel

theorem box14881_10_gram16_run : box14881_10_gram14_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram14_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram14_right

def box14881_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram14_right 0 0 1 11 (136672638913974) false).map Grid.toRows)
def box14881_10_gram16_left : Option (Grid 12) := box14881_10_gram16_leftRows.map Grid.ofRows
theorem box14881_10_gram16_left_eq : splitChild? row14881Orientation.signs box14881_10_gram14_right 0 0 1 11 (136672638913974) false = box14881_10_gram16_left := by decide +kernel

def box14881_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram14_right 0 0 1 11 (136672638913974) true).map Grid.toRows)
def box14881_10_gram16_right : Option (Grid 12) := box14881_10_gram16_rightRows.map Grid.ofRows
theorem box14881_10_gram16_right_eq : splitChild? row14881Orientation.signs box14881_10_gram14_right 0 0 1 11 (136672638913974) true = box14881_10_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
