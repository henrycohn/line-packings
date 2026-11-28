module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27702_8_start : Option (Grid 12) := box27702_8_startRows.map Grid.ofRows
theorem box27702_8_start_eq : (some (angleStart row27702Pattern row27702Cuts (206743370393976, 207112806300908))) = box27702_8_start := by decide +kernel

def box27702_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_start.bind (run row27702Orientation.signs 14 0xb296321092b6b29692b6b2962130321092b6b29692b6b296b386b041))).map Grid.toRows)
def box27702_8_gram0_run0 : Option (Grid 12) := box27702_8_gram0_run0Rows.map Grid.ofRows
theorem box27702_8_gram0_run0_eq : (box27702_8_start.bind (run row27702Orientation.signs 14 0xb296321092b6b29692b6b2962130321092b6b29692b6b296b386b041)) = box27702_8_gram0_run0 := by decide +kernel

theorem box27702_8_gram0_run : box27702_8_start.bind (run row27702Orientation.signs 14 0xb296321092b6b29692b6b2962130321092b6b29692b6b296b386b041) = box27702_8_gram0_run0 :=
  box27702_8_gram0_run0_eq

def box27702_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram0_run0 0 0 1 11 (106135562616473) false).map Grid.toRows)
def box27702_8_gram0_left : Option (Grid 12) := box27702_8_gram0_leftRows.map Grid.ofRows
theorem box27702_8_gram0_left_eq : splitChild? row27702Orientation.signs box27702_8_gram0_run0 0 0 1 11 (106135562616473) false = box27702_8_gram0_left := by decide +kernel

def box27702_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram0_run0 0 0 1 11 (106135562616473) true).map Grid.toRows)
def box27702_8_gram0_right : Option (Grid 12) := box27702_8_gram0_rightRows.map Grid.ofRows
theorem box27702_8_gram0_right_eq : splitChild? row27702Orientation.signs box27702_8_gram0_run0 0 0 1 11 (106135562616473) true = box27702_8_gram0_right := by decide +kernel

theorem box27702_8_gram1_run : box27702_8_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram0_left

def box27702_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram0_left 0 0 3 11 (-126943906612381) false).map Grid.toRows)
def box27702_8_gram1_left : Option (Grid 12) := box27702_8_gram1_leftRows.map Grid.ofRows
theorem box27702_8_gram1_left_eq : splitChild? row27702Orientation.signs box27702_8_gram0_left 0 0 3 11 (-126943906612381) false = box27702_8_gram1_left := by decide +kernel

def box27702_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram0_left 0 0 3 11 (-126943906612381) true).map Grid.toRows)
def box27702_8_gram1_right : Option (Grid 12) := box27702_8_gram1_rightRows.map Grid.ofRows
theorem box27702_8_gram1_right_eq : splitChild? row27702Orientation.signs box27702_8_gram0_left 0 0 3 11 (-126943906612381) true = box27702_8_gram1_right := by decide +kernel

theorem box27702_8_gram35_run : box27702_8_gram1_right.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram1_right :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram1_right

def box27702_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram1_right 0 0 1 11 (64183298507282) false).map Grid.toRows)
def box27702_8_gram35_left : Option (Grid 12) := box27702_8_gram35_leftRows.map Grid.ofRows
theorem box27702_8_gram35_left_eq : splitChild? row27702Orientation.signs box27702_8_gram1_right 0 0 1 11 (64183298507282) false = box27702_8_gram35_left := by decide +kernel

def box27702_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram1_right 0 0 1 11 (64183298507282) true).map Grid.toRows)
def box27702_8_gram35_right : Option (Grid 12) := box27702_8_gram35_rightRows.map Grid.ofRows
theorem box27702_8_gram35_right_eq : splitChild? row27702Orientation.signs box27702_8_gram1_right 0 0 1 11 (64183298507282) true = box27702_8_gram35_right := by decide +kernel

def box27702_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram35_right.bind (run row27702Orientation.signs 2 0x61b8b041))).map Grid.toRows)
def box27702_8_gram47_run0 : Option (Grid 12) := box27702_8_gram47_run0Rows.map Grid.ofRows
theorem box27702_8_gram47_run0_eq : (box27702_8_gram35_right.bind (run row27702Orientation.signs 2 0x61b8b041)) = box27702_8_gram47_run0 := by decide +kernel

theorem box27702_8_gram47_run : box27702_8_gram35_right.bind (run row27702Orientation.signs 2 0x61b8b041) = box27702_8_gram47_run0 :=
  box27702_8_gram47_run0_eq

def box27702_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram47_run0 0 0 3 11 (-86859456768118) false).map Grid.toRows)
def box27702_8_gram47_left : Option (Grid 12) := box27702_8_gram47_leftRows.map Grid.ofRows
theorem box27702_8_gram47_left_eq : splitChild? row27702Orientation.signs box27702_8_gram47_run0 0 0 3 11 (-86859456768118) false = box27702_8_gram47_left := by decide +kernel

def box27702_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram47_run0 0 0 3 11 (-86859456768118) true).map Grid.toRows)
def box27702_8_gram47_right : Option (Grid 12) := box27702_8_gram47_rightRows.map Grid.ofRows
theorem box27702_8_gram47_right_eq : splitChild? row27702Orientation.signs box27702_8_gram47_run0 0 0 3 11 (-86859456768118) true = box27702_8_gram47_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
