module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box13231_7_start : Option (Grid 12) := box13231_7_startRows.map Grid.ofRows
theorem box13231_7_start_eq : (some (angleStart row13231Pattern row13231Cuts (206373934487043, 206743370393976))) = box13231_7_start := by decide +kernel

def box13231_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_start.bind (run row13231Orientation.signs 7 0x213032102130321021303210b697))).map Grid.toRows)
def box13231_7_gram0_run0 : Option (Grid 12) := box13231_7_gram0_run0Rows.map Grid.ofRows
theorem box13231_7_gram0_run0_eq : (box13231_7_start.bind (run row13231Orientation.signs 7 0x213032102130321021303210b697)) = box13231_7_gram0_run0 := by decide +kernel

theorem box13231_7_gram0_run : box13231_7_start.bind (run row13231Orientation.signs 7 0x213032102130321021303210b697) = box13231_7_gram0_run0 :=
  box13231_7_gram0_run0_eq

def box13231_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
def box13231_7_gram0_left : Option (Grid 12) := box13231_7_gram0_leftRows.map Grid.ofRows
theorem box13231_7_gram0_left_eq : splitChild? row13231Orientation.signs box13231_7_gram0_run0 0 0 4 7 (-113944985933378) false = box13231_7_gram0_left := by decide +kernel

def box13231_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
def box13231_7_gram0_right : Option (Grid 12) := box13231_7_gram0_rightRows.map Grid.ofRows
theorem box13231_7_gram0_right_eq : splitChild? row13231Orientation.signs box13231_7_gram0_run0 0 0 4 7 (-113944985933378) true = box13231_7_gram0_right := by decide +kernel

theorem box13231_7_gram20_run : box13231_7_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_7_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_7_gram0_right

def box13231_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram0_right 0 0 3 4 (113188284582429) false).map Grid.toRows)
def box13231_7_gram20_left : Option (Grid 12) := box13231_7_gram20_leftRows.map Grid.ofRows
theorem box13231_7_gram20_left_eq : splitChild? row13231Orientation.signs box13231_7_gram0_right 0 0 3 4 (113188284582429) false = box13231_7_gram20_left := by decide +kernel

def box13231_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram0_right 0 0 3 4 (113188284582429) true).map Grid.toRows)
def box13231_7_gram20_right : Option (Grid 12) := box13231_7_gram20_rightRows.map Grid.ofRows
theorem box13231_7_gram20_right_eq : splitChild? row13231Orientation.signs box13231_7_gram0_right 0 0 3 4 (113188284582429) true = box13231_7_gram20_right := by decide +kernel

theorem box13231_7_gram21_run : box13231_7_gram20_left.bind (run row13231Orientation.signs 0 0x0) = box13231_7_gram20_left :=
  run_from_zero row13231Orientation.signs 0 box13231_7_gram20_left

def box13231_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram20_left 0 0 4 7 (-67545793703079) false).map Grid.toRows)
def box13231_7_gram21_left : Option (Grid 12) := box13231_7_gram21_leftRows.map Grid.ofRows
theorem box13231_7_gram21_left_eq : splitChild? row13231Orientation.signs box13231_7_gram20_left 0 0 4 7 (-67545793703079) false = box13231_7_gram21_left := by decide +kernel

def box13231_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram20_left 0 0 4 7 (-67545793703079) true).map Grid.toRows)
def box13231_7_gram21_right : Option (Grid 12) := box13231_7_gram21_rightRows.map Grid.ofRows
theorem box13231_7_gram21_right_eq : splitChild? row13231Orientation.signs box13231_7_gram20_left 0 0 4 7 (-67545793703079) true = box13231_7_gram21_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
