module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27034_7_start : Option (Grid 12) := box27034_7_startRows.map Grid.ofRows
theorem box27034_7_start_eq : (some (angleStart row27034Pattern row27034Cuts (206373934487043, 206743370393976))) = box27034_7_start := by decide +kernel

def box27034_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_start.bind (run row27034Orientation.signs 8 0x3210423021303210213032102130b051))).map Grid.toRows)
def box27034_7_gram0_run0 : Option (Grid 12) := box27034_7_gram0_run0Rows.map Grid.ofRows
theorem box27034_7_gram0_run0_eq : (box27034_7_start.bind (run row27034Orientation.signs 8 0x3210423021303210213032102130b051)) = box27034_7_gram0_run0 := by decide +kernel

theorem box27034_7_gram0_run : box27034_7_start.bind (run row27034Orientation.signs 8 0x3210423021303210213032102130b051) = box27034_7_gram0_run0 :=
  box27034_7_gram0_run0_eq

def box27034_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_run0 0 0 0 11 (17942588170656) false).map Grid.toRows)
def box27034_7_gram0_left : Option (Grid 12) := box27034_7_gram0_leftRows.map Grid.ofRows
theorem box27034_7_gram0_left_eq : splitChild? row27034Orientation.signs box27034_7_gram0_run0 0 0 0 11 (17942588170656) false = box27034_7_gram0_left := by decide +kernel

def box27034_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_run0 0 0 0 11 (17942588170656) true).map Grid.toRows)
def box27034_7_gram0_right : Option (Grid 12) := box27034_7_gram0_rightRows.map Grid.ofRows
theorem box27034_7_gram0_right_eq : splitChild? row27034Orientation.signs box27034_7_gram0_run0 0 0 0 11 (17942588170656) true = box27034_7_gram0_right := by decide +kernel

theorem box27034_7_gram1_run : box27034_7_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram0_left

def box27034_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_left 0 0 0 11 (-76457802941004) false).map Grid.toRows)
def box27034_7_gram1_left : Option (Grid 12) := box27034_7_gram1_leftRows.map Grid.ofRows
theorem box27034_7_gram1_left_eq : splitChild? row27034Orientation.signs box27034_7_gram0_left 0 0 0 11 (-76457802941004) false = box27034_7_gram1_left := by decide +kernel

def box27034_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_left 0 0 0 11 (-76457802941004) true).map Grid.toRows)
def box27034_7_gram1_right : Option (Grid 12) := box27034_7_gram1_rightRows.map Grid.ofRows
theorem box27034_7_gram1_right_eq : splitChild? row27034Orientation.signs box27034_7_gram0_left 0 0 0 11 (-76457802941004) true = box27034_7_gram1_right := by decide +kernel

theorem box27034_7_gram3_run : box27034_7_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram1_right

def box27034_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram1_right 0 0 4 6 (-113944985933378) false).map Grid.toRows)
def box27034_7_gram3_left : Option (Grid 12) := box27034_7_gram3_leftRows.map Grid.ofRows
theorem box27034_7_gram3_left_eq : splitChild? row27034Orientation.signs box27034_7_gram1_right 0 0 4 6 (-113944985933378) false = box27034_7_gram3_left := by decide +kernel

def box27034_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram1_right 0 0 4 6 (-113944985933378) true).map Grid.toRows)
def box27034_7_gram3_right : Option (Grid 12) := box27034_7_gram3_rightRows.map Grid.ofRows
theorem box27034_7_gram3_right_eq : splitChild? row27034Orientation.signs box27034_7_gram1_right 0 0 4 6 (-113944985933378) true = box27034_7_gram3_right := by decide +kernel

theorem box27034_7_gram114_run : box27034_7_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram0_right

def box27034_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_right 0 0 0 11 (112342979282316) false).map Grid.toRows)
def box27034_7_gram114_left : Option (Grid 12) := box27034_7_gram114_leftRows.map Grid.ofRows
theorem box27034_7_gram114_left_eq : splitChild? row27034Orientation.signs box27034_7_gram0_right 0 0 0 11 (112342979282316) false = box27034_7_gram114_left := by decide +kernel

def box27034_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram0_right 0 0 0 11 (112342979282316) true).map Grid.toRows)
def box27034_7_gram114_right : Option (Grid 12) := box27034_7_gram114_rightRows.map Grid.ofRows
theorem box27034_7_gram114_right_eq : splitChild? row27034Orientation.signs box27034_7_gram0_right 0 0 0 11 (112342979282316) true = box27034_7_gram114_right := by decide +kernel

theorem box27034_7_gram115_run : box27034_7_gram114_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram114_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram114_left

def box27034_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram114_left 0 0 0 6 (113944985933378) false).map Grid.toRows)
def box27034_7_gram115_left : Option (Grid 12) := box27034_7_gram115_leftRows.map Grid.ofRows
theorem box27034_7_gram115_left_eq : splitChild? row27034Orientation.signs box27034_7_gram114_left 0 0 0 6 (113944985933378) false = box27034_7_gram115_left := by decide +kernel

def box27034_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram114_left 0 0 0 6 (113944985933378) true).map Grid.toRows)
def box27034_7_gram115_right : Option (Grid 12) := box27034_7_gram115_rightRows.map Grid.ofRows
theorem box27034_7_gram115_right_eq : splitChild? row27034Orientation.signs box27034_7_gram114_left 0 0 0 6 (113944985933378) true = box27034_7_gram115_right := by decide +kernel

def box27034_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram115_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_7_gram205_run0 : Option (Grid 12) := box27034_7_gram205_run0Rows.map Grid.ofRows
theorem box27034_7_gram205_run0_eq : (box27034_7_gram115_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram205_run0 := by decide +kernel

theorem box27034_7_gram205_run : box27034_7_gram115_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram205_run0 :=
  box27034_7_gram205_run0_eq

def box27034_7_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram205_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
def box27034_7_gram205_left : Option (Grid 12) := box27034_7_gram205_leftRows.map Grid.ofRows
theorem box27034_7_gram205_left_eq : splitChild? row27034Orientation.signs box27034_7_gram205_run0 0 0 4 6 (-113944985933378) false = box27034_7_gram205_left := by decide +kernel

def box27034_7_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram205_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
def box27034_7_gram205_right : Option (Grid 12) := box27034_7_gram205_rightRows.map Grid.ofRows
theorem box27034_7_gram205_right_eq : splitChild? row27034Orientation.signs box27034_7_gram205_run0 0 0 4 6 (-113944985933378) true = box27034_7_gram205_right := by decide +kernel

theorem box27034_7_gram338_run : box27034_7_gram114_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram114_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram114_right

def box27034_7_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram114_right 0 0 0 6 (113944985933378) false).map Grid.toRows)
def box27034_7_gram338_left : Option (Grid 12) := box27034_7_gram338_leftRows.map Grid.ofRows
theorem box27034_7_gram338_left_eq : splitChild? row27034Orientation.signs box27034_7_gram114_right 0 0 0 6 (113944985933378) false = box27034_7_gram338_left := by decide +kernel

def box27034_7_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram114_right 0 0 0 6 (113944985933378) true).map Grid.toRows)
def box27034_7_gram338_right : Option (Grid 12) := box27034_7_gram338_rightRows.map Grid.ofRows
theorem box27034_7_gram338_right_eq : splitChild? row27034Orientation.signs box27034_7_gram114_right 0 0 0 6 (113944985933378) true = box27034_7_gram338_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
