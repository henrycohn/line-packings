module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21891 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21891_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21891Pattern row21891Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box21891_7_start : Option (Grid 12) := box21891_7_startRows.map Grid.ofRows
theorem box21891_7_start_eq : (some (angleStart row21891Pattern row21891Cuts (206373934487043, 206743370393976))) = box21891_7_start := by decide +kernel

def box21891_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_start.bind (run row21891Orientation.signs 1 0x8531))).map Grid.toRows)
def box21891_7_gram0_run0 : Option (Grid 12) := box21891_7_gram0_run0Rows.map Grid.ofRows
theorem box21891_7_gram0_run0_eq : (box21891_7_start.bind (run row21891Orientation.signs 1 0x8531)) = box21891_7_gram0_run0 := by decide +kernel

theorem box21891_7_gram0_run : box21891_7_start.bind (run row21891Orientation.signs 1 0x8531) = box21891_7_gram0_run0 :=
  box21891_7_gram0_run0_eq

def box21891_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram0_run0 0 0 2 4 (-106397841525646) false).map Grid.toRows)
def box21891_7_gram0_left : Option (Grid 12) := box21891_7_gram0_leftRows.map Grid.ofRows
theorem box21891_7_gram0_left_eq : splitChild? row21891Orientation.signs box21891_7_gram0_run0 0 0 2 4 (-106397841525646) false = box21891_7_gram0_left := by decide +kernel

def box21891_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram0_run0 0 0 2 4 (-106397841525646) true).map Grid.toRows)
def box21891_7_gram0_right : Option (Grid 12) := box21891_7_gram0_rightRows.map Grid.ofRows
theorem box21891_7_gram0_right_eq : splitChild? row21891Orientation.signs box21891_7_gram0_run0 0 0 2 4 (-106397841525646) true = box21891_7_gram0_right := by decide +kernel

theorem box21891_7_gram10_run : box21891_7_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_7_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_7_gram0_right

def box21891_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram0_right 0 0 2 4 (-63772221499213) false).map Grid.toRows)
def box21891_7_gram10_left : Option (Grid 12) := box21891_7_gram10_leftRows.map Grid.ofRows
theorem box21891_7_gram10_left_eq : splitChild? row21891Orientation.signs box21891_7_gram0_right 0 0 2 4 (-63772221499213) false = box21891_7_gram10_left := by decide +kernel

def box21891_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram0_right 0 0 2 4 (-63772221499213) true).map Grid.toRows)
def box21891_7_gram10_right : Option (Grid 12) := box21891_7_gram10_rightRows.map Grid.ofRows
theorem box21891_7_gram10_right_eq : splitChild? row21891Orientation.signs box21891_7_gram0_right 0 0 2 4 (-63772221499213) true = box21891_7_gram10_right := by decide +kernel

theorem box21891_7_gram11_run : box21891_7_gram10_left.bind (run row21891Orientation.signs 0 0x0) = box21891_7_gram10_left :=
  run_from_zero row21891Orientation.signs 0 box21891_7_gram10_left

def box21891_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram10_left 0 0 1 2 (82025656999830) false).map Grid.toRows)
def box21891_7_gram11_left : Option (Grid 12) := box21891_7_gram11_leftRows.map Grid.ofRows
theorem box21891_7_gram11_left_eq : splitChild? row21891Orientation.signs box21891_7_gram10_left 0 0 1 2 (82025656999830) false = box21891_7_gram11_left := by decide +kernel

def box21891_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram10_left 0 0 1 2 (82025656999830) true).map Grid.toRows)
def box21891_7_gram11_right : Option (Grid 12) := box21891_7_gram11_rightRows.map Grid.ofRows
theorem box21891_7_gram11_right_eq : splitChild? row21891Orientation.signs box21891_7_gram10_left 0 0 1 2 (82025656999830) true = box21891_7_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
