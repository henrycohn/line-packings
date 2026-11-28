module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27031_7_start : Option (Grid 12) := box27031_7_startRows.map Grid.ofRows
theorem box27031_7_start_eq : (some (angleStart row27031Pattern row27031Cuts (206373934487043, 206743370393976))) = box27031_7_start := by decide +kernel

def box27031_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083))).map Grid.toRows)
def box27031_7_gram0_run0 : Option (Grid 12) := box27031_7_gram0_run0Rows.map Grid.ofRows
theorem box27031_7_gram0_run0_eq : (box27031_7_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083)) = box27031_7_gram0_run0 := by decide +kernel

theorem box27031_7_gram0_run : box27031_7_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083) = box27031_7_gram0_run0 :=
  box27031_7_gram0_run0_eq

def box27031_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_run0 0 0 0 10 (-17942588170656) false).map Grid.toRows)
def box27031_7_gram0_left : Option (Grid 12) := box27031_7_gram0_leftRows.map Grid.ofRows
theorem box27031_7_gram0_left_eq : splitChild? row27031Orientation.signs box27031_7_gram0_run0 0 0 0 10 (-17942588170656) false = box27031_7_gram0_left := by decide +kernel

def box27031_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_run0 0 0 0 10 (-17942588170656) true).map Grid.toRows)
def box27031_7_gram0_right : Option (Grid 12) := box27031_7_gram0_rightRows.map Grid.ofRows
theorem box27031_7_gram0_right_eq : splitChild? row27031Orientation.signs box27031_7_gram0_run0 0 0 0 10 (-17942588170656) true = box27031_7_gram0_right := by decide +kernel

theorem box27031_7_gram1_run : box27031_7_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram0_left

def box27031_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_left 0 0 0 10 (-112342979282316) false).map Grid.toRows)
def box27031_7_gram1_left : Option (Grid 12) := box27031_7_gram1_leftRows.map Grid.ofRows
theorem box27031_7_gram1_left_eq : splitChild? row27031Orientation.signs box27031_7_gram0_left 0 0 0 10 (-112342979282316) false = box27031_7_gram1_left := by decide +kernel

def box27031_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_left 0 0 0 10 (-112342979282316) true).map Grid.toRows)
def box27031_7_gram1_right : Option (Grid 12) := box27031_7_gram1_rightRows.map Grid.ofRows
theorem box27031_7_gram1_right_eq : splitChild? row27031Orientation.signs box27031_7_gram0_left 0 0 0 10 (-112342979282316) true = box27031_7_gram1_right := by decide +kernel

theorem box27031_7_gram2_run : box27031_7_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram1_left

def box27031_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram1_left 0 0 0 7 (113944985933378) false).map Grid.toRows)
def box27031_7_gram2_left : Option (Grid 12) := box27031_7_gram2_leftRows.map Grid.ofRows
theorem box27031_7_gram2_left_eq : splitChild? row27031Orientation.signs box27031_7_gram1_left 0 0 0 7 (113944985933378) false = box27031_7_gram2_left := by decide +kernel

def box27031_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram1_left 0 0 0 7 (113944985933378) true).map Grid.toRows)
def box27031_7_gram2_right : Option (Grid 12) := box27031_7_gram2_rightRows.map Grid.ofRows
theorem box27031_7_gram2_right_eq : splitChild? row27031Orientation.signs box27031_7_gram1_left 0 0 0 7 (113944985933378) true = box27031_7_gram2_right := by decide +kernel

theorem box27031_7_gram121_run : box27031_7_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram1_right

def box27031_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram1_right 0 0 0 7 (113944985933378) false).map Grid.toRows)
def box27031_7_gram121_left : Option (Grid 12) := box27031_7_gram121_leftRows.map Grid.ofRows
theorem box27031_7_gram121_left_eq : splitChild? row27031Orientation.signs box27031_7_gram1_right 0 0 0 7 (113944985933378) false = box27031_7_gram121_left := by decide +kernel

def box27031_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram1_right 0 0 0 7 (113944985933378) true).map Grid.toRows)
def box27031_7_gram121_right : Option (Grid 12) := box27031_7_gram121_rightRows.map Grid.ofRows
theorem box27031_7_gram121_right_eq : splitChild? row27031Orientation.signs box27031_7_gram1_right 0 0 0 7 (113944985933378) true = box27031_7_gram121_right := by decide +kernel

def box27031_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram121_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_7_gram211_run0 : Option (Grid 12) := box27031_7_gram211_run0Rows.map Grid.ofRows
theorem box27031_7_gram211_run0_eq : (box27031_7_gram121_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram211_run0 := by decide +kernel

theorem box27031_7_gram211_run : box27031_7_gram121_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram211_run0 :=
  box27031_7_gram211_run0_eq

def box27031_7_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram211_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
def box27031_7_gram211_left : Option (Grid 12) := box27031_7_gram211_leftRows.map Grid.ofRows
theorem box27031_7_gram211_left_eq : splitChild? row27031Orientation.signs box27031_7_gram211_run0 0 0 4 7 (-113944985933378) false = box27031_7_gram211_left := by decide +kernel

def box27031_7_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram211_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
def box27031_7_gram211_right : Option (Grid 12) := box27031_7_gram211_rightRows.map Grid.ofRows
theorem box27031_7_gram211_right_eq : splitChild? row27031Orientation.signs box27031_7_gram211_run0 0 0 4 7 (-113944985933378) true = box27031_7_gram211_right := by decide +kernel

theorem box27031_7_gram342_run : box27031_7_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram0_right

def box27031_7_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_right 0 0 0 10 (76457802941004) false).map Grid.toRows)
def box27031_7_gram342_left : Option (Grid 12) := box27031_7_gram342_leftRows.map Grid.ofRows
theorem box27031_7_gram342_left_eq : splitChild? row27031Orientation.signs box27031_7_gram0_right 0 0 0 10 (76457802941004) false = box27031_7_gram342_left := by decide +kernel

def box27031_7_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram0_right 0 0 0 10 (76457802941004) true).map Grid.toRows)
def box27031_7_gram342_right : Option (Grid 12) := box27031_7_gram342_rightRows.map Grid.ofRows
theorem box27031_7_gram342_right_eq : splitChild? row27031Orientation.signs box27031_7_gram0_right 0 0 0 10 (76457802941004) true = box27031_7_gram342_right := by decide +kernel

theorem box27031_7_gram343_run : box27031_7_gram342_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram342_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram342_left

def box27031_7_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram342_left 0 0 4 7 (-113944985933378) false).map Grid.toRows)
def box27031_7_gram343_left : Option (Grid 12) := box27031_7_gram343_leftRows.map Grid.ofRows
theorem box27031_7_gram343_left_eq : splitChild? row27031Orientation.signs box27031_7_gram342_left 0 0 4 7 (-113944985933378) false = box27031_7_gram343_left := by decide +kernel

def box27031_7_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram342_left 0 0 4 7 (-113944985933378) true).map Grid.toRows)
def box27031_7_gram343_right : Option (Grid 12) := box27031_7_gram343_rightRows.map Grid.ofRows
theorem box27031_7_gram343_right_eq : splitChild? row27031Orientation.signs box27031_7_gram342_left 0 0 4 7 (-113944985933378) true = box27031_7_gram343_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
