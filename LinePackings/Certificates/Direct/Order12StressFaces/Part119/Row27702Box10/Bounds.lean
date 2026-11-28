module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27702_10_start : Option (Grid 12) := box27702_10_startRows.map Grid.ofRows
theorem box27702_10_start_eq : (some (angleStart row27702Pattern row27702Cuts (207482242207841, 207851678114774))) = box27702_10_start := by decide +kernel

def box27702_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_start.bind (run row27702Orientation.signs 10 0xb29692b6b2962130321092b6b29692b6b296b041))).map Grid.toRows)
def box27702_10_gram0_run0 : Option (Grid 12) := box27702_10_gram0_run0Rows.map Grid.ofRows
theorem box27702_10_gram0_run0_eq : (box27702_10_start.bind (run row27702Orientation.signs 10 0xb29692b6b2962130321092b6b29692b6b296b041)) = box27702_10_gram0_run0 := by decide +kernel

theorem box27702_10_gram0_run : box27702_10_start.bind (run row27702Orientation.signs 10 0xb29692b6b2962130321092b6b29692b6b296b041) = box27702_10_gram0_run0 :=
  box27702_10_gram0_run0_eq

def box27702_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram0_run0 0 0 1 11 (106455922269873) false).map Grid.toRows)
def box27702_10_gram0_left : Option (Grid 12) := box27702_10_gram0_leftRows.map Grid.ofRows
theorem box27702_10_gram0_left_eq : splitChild? row27702Orientation.signs box27702_10_gram0_run0 0 0 1 11 (106455922269873) false = box27702_10_gram0_left := by decide +kernel

def box27702_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram0_run0 0 0 1 11 (106455922269873) true).map Grid.toRows)
def box27702_10_gram0_right : Option (Grid 12) := box27702_10_gram0_rightRows.map Grid.ofRows
theorem box27702_10_gram0_right_eq : splitChild? row27702Orientation.signs box27702_10_gram0_run0 0 0 1 11 (106455922269873) true = box27702_10_gram0_right := by decide +kernel

theorem box27702_10_gram1_run : box27702_10_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram0_left

def box27702_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram0_left 0 0 3 11 (-128077471126078) false).map Grid.toRows)
def box27702_10_gram1_left : Option (Grid 12) := box27702_10_gram1_leftRows.map Grid.ofRows
theorem box27702_10_gram1_left_eq : splitChild? row27702Orientation.signs box27702_10_gram0_left 0 0 3 11 (-128077471126078) false = box27702_10_gram1_left := by decide +kernel

def box27702_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram0_left 0 0 3 11 (-128077471126078) true).map Grid.toRows)
def box27702_10_gram1_right : Option (Grid 12) := box27702_10_gram1_rightRows.map Grid.ofRows
theorem box27702_10_gram1_right_eq : splitChild? row27702Orientation.signs box27702_10_gram0_left 0 0 3 11 (-128077471126078) true = box27702_10_gram1_right := by decide +kernel

def box27702_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3))).map Grid.toRows)
def box27702_10_gram35_run0 : Option (Grid 12) := box27702_10_gram35_run0Rows.map Grid.ofRows
theorem box27702_10_gram35_run0_eq : (box27702_10_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3)) = box27702_10_gram35_run0 := by decide +kernel

theorem box27702_10_gram35_run : box27702_10_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3) = box27702_10_gram35_run0 :=
  box27702_10_gram35_run0_eq

def box27702_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram35_run0 0 0 1 11 (65430820567061) false).map Grid.toRows)
def box27702_10_gram35_left : Option (Grid 12) := box27702_10_gram35_leftRows.map Grid.ofRows
theorem box27702_10_gram35_left_eq : splitChild? row27702Orientation.signs box27702_10_gram35_run0 0 0 1 11 (65430820567061) false = box27702_10_gram35_left := by decide +kernel

def box27702_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram35_run0 0 0 1 11 (65430820567061) true).map Grid.toRows)
def box27702_10_gram35_right : Option (Grid 12) := box27702_10_gram35_rightRows.map Grid.ofRows
theorem box27702_10_gram35_right_eq : splitChild? row27702Orientation.signs box27702_10_gram35_run0 0 0 1 11 (65430820567061) true = box27702_10_gram35_right := by decide +kernel

def box27702_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_10_gram49_run0 : Option (Grid 12) := box27702_10_gram49_run0Rows.map Grid.ofRows
theorem box27702_10_gram49_run0_eq : (box27702_10_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_10_gram49_run0 := by decide +kernel

theorem box27702_10_gram49_run : box27702_10_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_10_gram49_run0 :=
  box27702_10_gram49_run0_eq

def box27702_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram49_run0 0 0 3 11 (-88190367631730) false).map Grid.toRows)
def box27702_10_gram49_left : Option (Grid 12) := box27702_10_gram49_leftRows.map Grid.ofRows
theorem box27702_10_gram49_left_eq : splitChild? row27702Orientation.signs box27702_10_gram49_run0 0 0 3 11 (-88190367631730) false = box27702_10_gram49_left := by decide +kernel

def box27702_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram49_run0 0 0 3 11 (-88190367631730) true).map Grid.toRows)
def box27702_10_gram49_right : Option (Grid 12) := box27702_10_gram49_rightRows.map Grid.ofRows
theorem box27702_10_gram49_right_eq : splitChild? row27702Orientation.signs box27702_10_gram49_run0 0 0 3 11 (-88190367631730) true = box27702_10_gram49_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
