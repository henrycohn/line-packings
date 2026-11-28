module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30654_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30654_7_start : Option (Grid 12) := box30654_7_startRows.map Grid.ofRows
theorem box30654_7_start_eq : (some (angleStart row30654Pattern row30654Cuts (206373934487043, 206743370393976))) = box30654_7_start := by decide +kernel

def box30654_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_start.bind (run row30654Orientation.signs 1 0xa384))).map Grid.toRows)
def box30654_7_gram0_run0 : Option (Grid 12) := box30654_7_gram0_run0Rows.map Grid.ofRows
theorem box30654_7_gram0_run0_eq : (box30654_7_start.bind (run row30654Orientation.signs 1 0xa384)) = box30654_7_gram0_run0 := by decide +kernel

theorem box30654_7_gram0_run : box30654_7_start.bind (run row30654Orientation.signs 1 0xa384) = box30654_7_gram0_run0 :=
  box30654_7_gram0_run0_eq

def box30654_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram0_run0 0 0 6 7 (113944985933378) false).map Grid.toRows)
def box30654_7_gram0_left : Option (Grid 12) := box30654_7_gram0_leftRows.map Grid.ofRows
theorem box30654_7_gram0_left_eq : splitChild? row30654Orientation.signs box30654_7_gram0_run0 0 0 6 7 (113944985933378) false = box30654_7_gram0_left := by decide +kernel

def box30654_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram0_run0 0 0 6 7 (113944985933378) true).map Grid.toRows)
def box30654_7_gram0_right : Option (Grid 12) := box30654_7_gram0_rightRows.map Grid.ofRows
theorem box30654_7_gram0_right_eq : splitChild? row30654Orientation.signs box30654_7_gram0_run0 0 0 6 7 (113944985933378) true = box30654_7_gram0_right := by decide +kernel

theorem box30654_7_gram1_run : box30654_7_gram0_left.bind (run row30654Orientation.signs 0 0x0) = box30654_7_gram0_left :=
  run_from_zero row30654Orientation.signs 0 box30654_7_gram0_left

def box30654_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram0_left 0 0 6 8 (-113944985933378) false).map Grid.toRows)
def box30654_7_gram1_left : Option (Grid 12) := box30654_7_gram1_leftRows.map Grid.ofRows
theorem box30654_7_gram1_left_eq : splitChild? row30654Orientation.signs box30654_7_gram0_left 0 0 6 8 (-113944985933378) false = box30654_7_gram1_left := by decide +kernel

def box30654_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram0_left 0 0 6 8 (-113944985933378) true).map Grid.toRows)
def box30654_7_gram1_right : Option (Grid 12) := box30654_7_gram1_rightRows.map Grid.ofRows
theorem box30654_7_gram1_right_eq : splitChild? row30654Orientation.signs box30654_7_gram0_left 0 0 6 8 (-113944985933378) true = box30654_7_gram1_right := by decide +kernel

theorem box30654_7_gram7_run : box30654_7_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_7_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_7_gram1_right

def box30654_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram1_right 0 0 6 7 (67545793703079) false).map Grid.toRows)
def box30654_7_gram7_left : Option (Grid 12) := box30654_7_gram7_leftRows.map Grid.ofRows
theorem box30654_7_gram7_left_eq : splitChild? row30654Orientation.signs box30654_7_gram1_right 0 0 6 7 (67545793703079) false = box30654_7_gram7_left := by decide +kernel

def box30654_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram1_right 0 0 6 7 (67545793703079) true).map Grid.toRows)
def box30654_7_gram7_right : Option (Grid 12) := box30654_7_gram7_rightRows.map Grid.ofRows
theorem box30654_7_gram7_right_eq : splitChild? row30654Orientation.signs box30654_7_gram1_right 0 0 6 7 (67545793703079) true = box30654_7_gram7_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
