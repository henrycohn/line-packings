module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27688_10_start : Option (Grid 12) := box27688_10_startRows.map Grid.ofRows
theorem box27688_10_start_eq : (some (angleStart row27688Pattern row27688Cuts (207482242207841, 207851678114774))) = box27688_10_start := by decide +kernel

def box27688_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_start.bind (run row27688Orientation.signs 8 0x97b476b24351321073a8b27654812130))).map Grid.toRows)
def box27688_10_gram0_run0 : Option (Grid 12) := box27688_10_gram0_run0Rows.map Grid.ofRows
theorem box27688_10_gram0_run0_eq : (box27688_10_start.bind (run row27688Orientation.signs 8 0x97b476b24351321073a8b27654812130)) = box27688_10_gram0_run0 := by decide +kernel

theorem box27688_10_gram0_run : box27688_10_start.bind (run row27688Orientation.signs 8 0x97b476b24351321073a8b27654812130) = box27688_10_gram0_run0 :=
  box27688_10_gram0_run0_eq

def box27688_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram0_run0 0 0 1 7 (-114965182942013) false).map Grid.toRows)
def box27688_10_gram0_left : Option (Grid 12) := box27688_10_gram0_leftRows.map Grid.ofRows
theorem box27688_10_gram0_left_eq : splitChild? row27688Orientation.signs box27688_10_gram0_run0 0 0 1 7 (-114965182942013) false = box27688_10_gram0_left := by decide +kernel

def box27688_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram0_run0 0 0 1 7 (-114965182942013) true).map Grid.toRows)
def box27688_10_gram0_right : Option (Grid 12) := box27688_10_gram0_rightRows.map Grid.ofRows
theorem box27688_10_gram0_right_eq : splitChild? row27688Orientation.signs box27688_10_gram0_run0 0 0 1 7 (-114965182942013) true = box27688_10_gram0_right := by decide +kernel

theorem box27688_10_gram16_run : box27688_10_gram0_right.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram0_right :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram0_right

def box27688_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram0_right 0 0 3 7 (100724898904024) false).map Grid.toRows)
def box27688_10_gram16_left : Option (Grid 12) := box27688_10_gram16_leftRows.map Grid.ofRows
theorem box27688_10_gram16_left_eq : splitChild? row27688Orientation.signs box27688_10_gram0_right 0 0 3 7 (100724898904024) false = box27688_10_gram16_left := by decide +kernel

def box27688_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram0_right 0 0 3 7 (100724898904024) true).map Grid.toRows)
def box27688_10_gram16_right : Option (Grid 12) := box27688_10_gram16_rightRows.map Grid.ofRows
theorem box27688_10_gram16_right_eq : splitChild? row27688Orientation.signs box27688_10_gram0_right 0 0 3 7 (100724898904024) true = box27688_10_gram16_right := by decide +kernel

theorem box27688_10_gram17_run : box27688_10_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram16_left

def box27688_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram16_left 0 0 1 7 (-69685450903132) false).map Grid.toRows)
def box27688_10_gram17_left : Option (Grid 12) := box27688_10_gram17_leftRows.map Grid.ofRows
theorem box27688_10_gram17_left_eq : splitChild? row27688Orientation.signs box27688_10_gram16_left 0 0 1 7 (-69685450903132) false = box27688_10_gram17_left := by decide +kernel

def box27688_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram16_left 0 0 1 7 (-69685450903132) true).map Grid.toRows)
def box27688_10_gram17_right : Option (Grid 12) := box27688_10_gram17_rightRows.map Grid.ofRows
theorem box27688_10_gram17_right_eq : splitChild? row27688Orientation.signs box27688_10_gram16_left 0 0 1 7 (-69685450903132) true = box27688_10_gram17_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
