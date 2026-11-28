module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box30498_3_start : Option (Grid 12) := box30498_3_startRows.map Grid.ofRows
theorem box30498_3_start_eq : (some (angleStart row30498Pattern row30498Cuts (204896190859312, 205265626766245))) = box30498_3_start := by decide +kernel

def box30498_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_start.bind (run row30498Orientation.signs 1 0x9574))).map Grid.toRows)
def box30498_3_gram0_run0 : Option (Grid 12) := box30498_3_gram0_run0Rows.map Grid.ofRows
theorem box30498_3_gram0_run0_eq : (box30498_3_start.bind (run row30498Orientation.signs 1 0x9574)) = box30498_3_gram0_run0 := by decide +kernel

theorem box30498_3_gram0_run : box30498_3_start.bind (run row30498Orientation.signs 1 0x9574) = box30498_3_gram0_run0 :=
  box30498_3_gram0_run0_eq

def box30498_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram0_run0 0 0 2 10 (-111046945961444) false).map Grid.toRows)
def box30498_3_gram0_left : Option (Grid 12) := box30498_3_gram0_leftRows.map Grid.ofRows
theorem box30498_3_gram0_left_eq : splitChild? row30498Orientation.signs box30498_3_gram0_run0 0 0 2 10 (-111046945961444) false = box30498_3_gram0_left := by decide +kernel

def box30498_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram0_run0 0 0 2 10 (-111046945961444) true).map Grid.toRows)
def box30498_3_gram0_right : Option (Grid 12) := box30498_3_gram0_rightRows.map Grid.ofRows
theorem box30498_3_gram0_right_eq : splitChild? row30498Orientation.signs box30498_3_gram0_run0 0 0 2 10 (-111046945961444) true = box30498_3_gram0_right := by decide +kernel

theorem box30498_3_gram10_run : box30498_3_gram0_right.bind (run row30498Orientation.signs 0 0x0) = box30498_3_gram0_right :=
  run_from_zero row30498Orientation.signs 0 box30498_3_gram0_right

def box30498_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram0_right 0 0 5 10 (101299225974199) false).map Grid.toRows)
def box30498_3_gram10_left : Option (Grid 12) := box30498_3_gram10_leftRows.map Grid.ofRows
theorem box30498_3_gram10_left_eq : splitChild? row30498Orientation.signs box30498_3_gram0_right 0 0 5 10 (101299225974199) false = box30498_3_gram10_left := by decide +kernel

def box30498_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram0_right 0 0 5 10 (101299225974199) true).map Grid.toRows)
def box30498_3_gram10_right : Option (Grid 12) := box30498_3_gram10_rightRows.map Grid.ofRows
theorem box30498_3_gram10_right_eq : splitChild? row30498Orientation.signs box30498_3_gram0_right 0 0 5 10 (101299225974199) true = box30498_3_gram10_right := by decide +kernel

theorem box30498_3_gram11_run : box30498_3_gram10_left.bind (run row30498Orientation.signs 0 0x0) = box30498_3_gram10_left :=
  run_from_zero row30498Orientation.signs 0 box30498_3_gram10_left

def box30498_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram10_left 0 0 2 10 (-63937605559043) false).map Grid.toRows)
def box30498_3_gram11_left : Option (Grid 12) := box30498_3_gram11_leftRows.map Grid.ofRows
theorem box30498_3_gram11_left_eq : splitChild? row30498Orientation.signs box30498_3_gram10_left 0 0 2 10 (-63937605559043) false = box30498_3_gram11_left := by decide +kernel

def box30498_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram10_left 0 0 2 10 (-63937605559043) true).map Grid.toRows)
def box30498_3_gram11_right : Option (Grid 12) := box30498_3_gram11_rightRows.map Grid.ofRows
theorem box30498_3_gram11_right_eq : splitChild? row30498Orientation.signs box30498_3_gram10_left 0 0 2 10 (-63937605559043) true = box30498_3_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
