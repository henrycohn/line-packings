module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box11439_7_start : Option (Grid 12) := box11439_7_startRows.map Grid.ofRows
theorem box11439_7_start_eq : (some (angleStart row11439Pattern row11439Cuts (206373934487043, 206743370393976))) = box11439_7_start := by decide +kernel

def box11439_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_start.bind (run row11439Orientation.signs 5 0x40312130425363723270))).map Grid.toRows)
def box11439_7_gram0_run0 : Option (Grid 12) := box11439_7_gram0_run0Rows.map Grid.ofRows
theorem box11439_7_gram0_run0_eq : (box11439_7_start.bind (run row11439Orientation.signs 5 0x40312130425363723270)) = box11439_7_gram0_run0 := by decide +kernel

theorem box11439_7_gram0_run : box11439_7_start.bind (run row11439Orientation.signs 5 0x40312130425363723270) = box11439_7_gram0_run0 :=
  box11439_7_gram0_run0_eq

def box11439_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram0_run0 0 0 3 5 (-113944985933378) false).map Grid.toRows)
def box11439_7_gram0_left : Option (Grid 12) := box11439_7_gram0_leftRows.map Grid.ofRows
theorem box11439_7_gram0_left_eq : splitChild? row11439Orientation.signs box11439_7_gram0_run0 0 0 3 5 (-113944985933378) false = box11439_7_gram0_left := by decide +kernel

def box11439_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram0_run0 0 0 3 5 (-113944985933378) true).map Grid.toRows)
def box11439_7_gram0_right : Option (Grid 12) := box11439_7_gram0_rightRows.map Grid.ofRows
theorem box11439_7_gram0_right_eq : splitChild? row11439Orientation.signs box11439_7_gram0_run0 0 0 3 5 (-113944985933378) true = box11439_7_gram0_right := by decide +kernel

theorem box11439_7_gram12_run : box11439_7_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram0_right

def box11439_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram0_right 0 0 3 10 (-113944985933378) false).map Grid.toRows)
def box11439_7_gram12_left : Option (Grid 12) := box11439_7_gram12_leftRows.map Grid.ofRows
theorem box11439_7_gram12_left_eq : splitChild? row11439Orientation.signs box11439_7_gram0_right 0 0 3 10 (-113944985933378) false = box11439_7_gram12_left := by decide +kernel

def box11439_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram0_right 0 0 3 10 (-113944985933378) true).map Grid.toRows)
def box11439_7_gram12_right : Option (Grid 12) := box11439_7_gram12_rightRows.map Grid.ofRows
theorem box11439_7_gram12_right_eq : splitChild? row11439Orientation.signs box11439_7_gram0_right 0 0 3 10 (-113944985933378) true = box11439_7_gram12_right := by decide +kernel

theorem box11439_7_gram13_run : box11439_7_gram12_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram12_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram12_left

def box11439_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram12_left 0 0 0 5 (113188284582429) false).map Grid.toRows)
def box11439_7_gram13_left : Option (Grid 12) := box11439_7_gram13_leftRows.map Grid.ofRows
theorem box11439_7_gram13_left_eq : splitChild? row11439Orientation.signs box11439_7_gram12_left 0 0 0 5 (113188284582429) false = box11439_7_gram13_left := by decide +kernel

def box11439_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram12_left 0 0 0 5 (113188284582429) true).map Grid.toRows)
def box11439_7_gram13_right : Option (Grid 12) := box11439_7_gram13_rightRows.map Grid.ofRows
theorem box11439_7_gram13_right_eq : splitChild? row11439Orientation.signs box11439_7_gram12_left 0 0 0 5 (113188284582429) true = box11439_7_gram13_right := by decide +kernel

theorem box11439_7_gram14_run : box11439_7_gram13_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram13_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram13_left

def box11439_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram13_left 0 0 3 5 (-67545793703079) false).map Grid.toRows)
def box11439_7_gram14_left : Option (Grid 12) := box11439_7_gram14_leftRows.map Grid.ofRows
theorem box11439_7_gram14_left_eq : splitChild? row11439Orientation.signs box11439_7_gram13_left 0 0 3 5 (-67545793703079) false = box11439_7_gram14_left := by decide +kernel

def box11439_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram13_left 0 0 3 5 (-67545793703079) true).map Grid.toRows)
def box11439_7_gram14_right : Option (Grid 12) := box11439_7_gram14_rightRows.map Grid.ofRows
theorem box11439_7_gram14_right_eq : splitChild? row11439Orientation.signs box11439_7_gram13_left 0 0 3 5 (-67545793703079) true = box11439_7_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
