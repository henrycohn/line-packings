module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27768_7_start : Option (Grid 12) := box27768_7_startRows.map Grid.ofRows
theorem box27768_7_start_eq : (some (angleStart row27768Pattern row27768Cuts (206373934487043, 206743370393976))) = box27768_7_start := by decide +kernel

def box27768_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210))).map Grid.toRows)
def box27768_7_gram0_run0 : Option (Grid 12) := box27768_7_gram0_run0Rows.map Grid.ofRows
theorem box27768_7_gram0_run0_eq : (box27768_7_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210)) = box27768_7_gram0_run0 := by decide +kernel

theorem box27768_7_gram0_run : box27768_7_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210) = box27768_7_gram0_run0 :=
  box27768_7_gram0_run0_eq

def box27768_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_run0 0 0 0 5 (116139792878994) false).map Grid.toRows)
def box27768_7_gram0_left : Option (Grid 12) := box27768_7_gram0_leftRows.map Grid.ofRows
theorem box27768_7_gram0_left_eq : splitChild? row27768Orientation.signs box27768_7_gram0_run0 0 0 0 5 (116139792878994) false = box27768_7_gram0_left := by decide +kernel

def box27768_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_run0 0 0 0 5 (116139792878994) true).map Grid.toRows)
def box27768_7_gram0_right : Option (Grid 12) := box27768_7_gram0_rightRows.map Grid.ofRows
theorem box27768_7_gram0_right_eq : splitChild? row27768Orientation.signs box27768_7_gram0_run0 0 0 0 5 (116139792878994) true = box27768_7_gram0_right := by decide +kernel

theorem box27768_7_gram1_run : box27768_7_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram0_left

def box27768_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_left 0 0 1 2 (86702370399419) false).map Grid.toRows)
def box27768_7_gram1_left : Option (Grid 12) := box27768_7_gram1_leftRows.map Grid.ofRows
theorem box27768_7_gram1_left_eq : splitChild? row27768Orientation.signs box27768_7_gram0_left 0 0 1 2 (86702370399419) false = box27768_7_gram1_left := by decide +kernel

def box27768_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_left 0 0 1 2 (86702370399419) true).map Grid.toRows)
def box27768_7_gram1_right : Option (Grid 12) := box27768_7_gram1_rightRows.map Grid.ofRows
theorem box27768_7_gram1_right_eq : splitChild? row27768Orientation.signs box27768_7_gram0_left 0 0 1 2 (86702370399419) true = box27768_7_gram1_right := by decide +kernel

theorem box27768_7_gram2_run : box27768_7_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram1_left

def box27768_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram1_left 0 0 0 5 (70838004121503) false).map Grid.toRows)
def box27768_7_gram2_left : Option (Grid 12) := box27768_7_gram2_leftRows.map Grid.ofRows
theorem box27768_7_gram2_left_eq : splitChild? row27768Orientation.signs box27768_7_gram1_left 0 0 0 5 (70838004121503) false = box27768_7_gram2_left := by decide +kernel

def box27768_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram1_left 0 0 0 5 (70838004121503) true).map Grid.toRows)
def box27768_7_gram2_right : Option (Grid 12) := box27768_7_gram2_rightRows.map Grid.ofRows
theorem box27768_7_gram2_right_eq : splitChild? row27768Orientation.signs box27768_7_gram1_left 0 0 0 5 (70838004121503) true = box27768_7_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
