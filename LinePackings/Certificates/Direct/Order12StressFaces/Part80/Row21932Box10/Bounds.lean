module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21932_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21932Pattern row21932Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box21932_10_start : Option (Grid 12) := box21932_10_startRows.map Grid.ofRows
theorem box21932_10_start_eq : (some (angleStart row21932Pattern row21932Cuts (207482242207841, 207851678114774))) = box21932_10_start := by decide +kernel

def box21932_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_start.bind (run row21932Orientation.signs 3 0x735185319460))).map Grid.toRows)
def box21932_10_gram0_run0 : Option (Grid 12) := box21932_10_gram0_run0Rows.map Grid.ofRows
theorem box21932_10_gram0_run0_eq : (box21932_10_start.bind (run row21932Orientation.signs 3 0x735185319460)) = box21932_10_gram0_run0 := by decide +kernel

theorem box21932_10_gram0_run : box21932_10_start.bind (run row21932Orientation.signs 3 0x735185319460) = box21932_10_gram0_run0 :=
  box21932_10_gram0_run0_eq

def box21932_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram0_run0 0 0 2 4 (-106623297019088) false).map Grid.toRows)
def box21932_10_gram0_left : Option (Grid 12) := box21932_10_gram0_leftRows.map Grid.ofRows
theorem box21932_10_gram0_left_eq : splitChild? row21932Orientation.signs box21932_10_gram0_run0 0 0 2 4 (-106623297019088) false = box21932_10_gram0_left := by decide +kernel

def box21932_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram0_run0 0 0 2 4 (-106623297019088) true).map Grid.toRows)
def box21932_10_gram0_right : Option (Grid 12) := box21932_10_gram0_rightRows.map Grid.ofRows
theorem box21932_10_gram0_right_eq : splitChild? row21932Orientation.signs box21932_10_gram0_run0 0 0 2 4 (-106623297019088) true = box21932_10_gram0_right := by decide +kernel

theorem box21932_10_gram14_run : box21932_10_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_10_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_10_gram0_right

def box21932_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram0_right 0 0 2 4 (-65514507941669) false).map Grid.toRows)
def box21932_10_gram14_left : Option (Grid 12) := box21932_10_gram14_leftRows.map Grid.ofRows
theorem box21932_10_gram14_left_eq : splitChild? row21932Orientation.signs box21932_10_gram0_right 0 0 2 4 (-65514507941669) false = box21932_10_gram14_left := by decide +kernel

def box21932_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram0_right 0 0 2 4 (-65514507941669) true).map Grid.toRows)
def box21932_10_gram14_right : Option (Grid 12) := box21932_10_gram14_rightRows.map Grid.ofRows
theorem box21932_10_gram14_right_eq : splitChild? row21932Orientation.signs box21932_10_gram0_right 0 0 2 4 (-65514507941669) true = box21932_10_gram14_right := by decide +kernel

theorem box21932_10_gram15_run : box21932_10_gram14_left.bind (run row21932Orientation.signs 0 0x0) = box21932_10_gram14_left :=
  run_from_zero row21932Orientation.signs 0 box21932_10_gram14_left

def box21932_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram14_left 0 0 1 2 (84440654735152) false).map Grid.toRows)
def box21932_10_gram15_left : Option (Grid 12) := box21932_10_gram15_leftRows.map Grid.ofRows
theorem box21932_10_gram15_left_eq : splitChild? row21932Orientation.signs box21932_10_gram14_left 0 0 1 2 (84440654735152) false = box21932_10_gram15_left := by decide +kernel

def box21932_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram14_left 0 0 1 2 (84440654735152) true).map Grid.toRows)
def box21932_10_gram15_right : Option (Grid 12) := box21932_10_gram15_rightRows.map Grid.ofRows
theorem box21932_10_gram15_right_eq : splitChild? row21932Orientation.signs box21932_10_gram14_left 0 0 1 2 (84440654735152) true = box21932_10_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
