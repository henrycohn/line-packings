module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27702_7_start : Option (Grid 12) := box27702_7_startRows.map Grid.ofRows
theorem box27702_7_start_eq : (some (angleStart row27702Pattern row27702Cuts (206373934487043, 206743370393976))) = box27702_7_start := by decide +kernel

def box27702_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_start.bind (run row27702Orientation.signs 13 0xb296321092b6b2962130321092b6b296213092b6b296b386b041))).map Grid.toRows)
def box27702_7_gram0_run0 : Option (Grid 12) := box27702_7_gram0_run0Rows.map Grid.ofRows
theorem box27702_7_gram0_run0_eq : (box27702_7_start.bind (run row27702Orientation.signs 13 0xb296321092b6b2962130321092b6b296213092b6b296b386b041)) = box27702_7_gram0_run0 := by decide +kernel

theorem box27702_7_gram0_run : box27702_7_start.bind (run row27702Orientation.signs 13 0xb296321092b6b2962130321092b6b296213092b6b296b386b041) = box27702_7_gram0_run0 :=
  box27702_7_gram0_run0_eq

def box27702_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram0_run0 0 0 1 11 (105967486754700) false).map Grid.toRows)
def box27702_7_gram0_left : Option (Grid 12) := box27702_7_gram0_leftRows.map Grid.ofRows
theorem box27702_7_gram0_left_eq : splitChild? row27702Orientation.signs box27702_7_gram0_run0 0 0 1 11 (105967486754700) false = box27702_7_gram0_left := by decide +kernel

def box27702_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram0_run0 0 0 1 11 (105967486754700) true).map Grid.toRows)
def box27702_7_gram0_right : Option (Grid 12) := box27702_7_gram0_rightRows.map Grid.ofRows
theorem box27702_7_gram0_right_eq : splitChild? row27702Orientation.signs box27702_7_gram0_run0 0 0 1 11 (105967486754700) true = box27702_7_gram0_right := by decide +kernel

theorem box27702_7_gram1_run : box27702_7_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram0_left

def box27702_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram0_left 0 0 3 11 (-126379104998198) false).map Grid.toRows)
def box27702_7_gram1_left : Option (Grid 12) := box27702_7_gram1_leftRows.map Grid.ofRows
theorem box27702_7_gram1_left_eq : splitChild? row27702Orientation.signs box27702_7_gram0_left 0 0 3 11 (-126379104998198) false = box27702_7_gram1_left := by decide +kernel

def box27702_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram0_left 0 0 3 11 (-126379104998198) true).map Grid.toRows)
def box27702_7_gram1_right : Option (Grid 12) := box27702_7_gram1_rightRows.map Grid.ofRows
theorem box27702_7_gram1_right_eq : splitChild? row27702Orientation.signs box27702_7_gram0_left 0 0 3 11 (-126379104998198) true = box27702_7_gram1_right := by decide +kernel

def box27702_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram1_right.bind (run row27702Orientation.signs 1 0x43b9))).map Grid.toRows)
def box27702_7_gram35_run0 : Option (Grid 12) := box27702_7_gram35_run0Rows.map Grid.ofRows
theorem box27702_7_gram35_run0_eq : (box27702_7_gram1_right.bind (run row27702Orientation.signs 1 0x43b9)) = box27702_7_gram35_run0 := by decide +kernel

theorem box27702_7_gram35_run : box27702_7_gram1_right.bind (run row27702Orientation.signs 1 0x43b9) = box27702_7_gram35_run0 :=
  box27702_7_gram35_run0_eq

def box27702_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram35_run0 0 0 1 11 (63557044113740) false).map Grid.toRows)
def box27702_7_gram35_left : Option (Grid 12) := box27702_7_gram35_leftRows.map Grid.ofRows
theorem box27702_7_gram35_left_eq : splitChild? row27702Orientation.signs box27702_7_gram35_run0 0 0 1 11 (63557044113740) false = box27702_7_gram35_left := by decide +kernel

def box27702_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram35_run0 0 0 1 11 (63557044113740) true).map Grid.toRows)
def box27702_7_gram35_right : Option (Grid 12) := box27702_7_gram35_rightRows.map Grid.ofRows
theorem box27702_7_gram35_right_eq : splitChild? row27702Orientation.signs box27702_7_gram35_run0 0 0 1 11 (63557044113740) true = box27702_7_gram35_right := by decide +kernel

def box27702_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_7_gram47_run0 : Option (Grid 12) := box27702_7_gram47_run0Rows.map Grid.ofRows
theorem box27702_7_gram47_run0_eq : (box27702_7_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_7_gram47_run0 := by decide +kernel

theorem box27702_7_gram47_run : box27702_7_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_7_gram47_run0 :=
  box27702_7_gram47_run0_eq

def box27702_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram47_run0 0 0 3 11 (-86196972300309) false).map Grid.toRows)
def box27702_7_gram47_left : Option (Grid 12) := box27702_7_gram47_leftRows.map Grid.ofRows
theorem box27702_7_gram47_left_eq : splitChild? row27702Orientation.signs box27702_7_gram47_run0 0 0 3 11 (-86196972300309) false = box27702_7_gram47_left := by decide +kernel

def box27702_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram47_run0 0 0 3 11 (-86196972300309) true).map Grid.toRows)
def box27702_7_gram47_right : Option (Grid 12) := box27702_7_gram47_rightRows.map Grid.ofRows
theorem box27702_7_gram47_right_eq : splitChild? row27702Orientation.signs box27702_7_gram47_run0 0 0 3 11 (-86196972300309) true = box27702_7_gram47_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
