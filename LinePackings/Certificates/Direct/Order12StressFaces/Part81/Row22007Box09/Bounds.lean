module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box22007_9_start : Option (Grid 12) := box22007_9_startRows.map Grid.ofRows
theorem box22007_9_start_eq : (some (angleStart row22007Pattern row22007Cuts (207112806300908, 207482242207841))) = box22007_9_start := by decide +kernel

def box22007_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_start.bind (run row22007Orientation.signs 2 0x85312130))).map Grid.toRows)
def box22007_9_gram0_run0 : Option (Grid 12) := box22007_9_gram0_run0Rows.map Grid.ofRows
theorem box22007_9_gram0_run0_eq : (box22007_9_start.bind (run row22007Orientation.signs 2 0x85312130)) = box22007_9_gram0_run0 := by decide +kernel

theorem box22007_9_gram0_run : box22007_9_start.bind (run row22007Orientation.signs 2 0x85312130) = box22007_9_gram0_run0 :=
  box22007_9_gram0_run0_eq

def box22007_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram0_run0 0 0 0 7 (129568953747224) false).map Grid.toRows)
def box22007_9_gram0_left : Option (Grid 12) := box22007_9_gram0_leftRows.map Grid.ofRows
theorem box22007_9_gram0_left_eq : splitChild? row22007Orientation.signs box22007_9_gram0_run0 0 0 0 7 (129568953747224) false = box22007_9_gram0_left := by decide +kernel

def box22007_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram0_run0 0 0 0 7 (129568953747224) true).map Grid.toRows)
def box22007_9_gram0_right : Option (Grid 12) := box22007_9_gram0_rightRows.map Grid.ofRows
theorem box22007_9_gram0_right_eq : splitChild? row22007Orientation.signs box22007_9_gram0_run0 0 0 0 7 (129568953747224) true = box22007_9_gram0_right := by decide +kernel

def box22007_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram0_right.bind (run row22007Orientation.signs 4 0x2153213032102153))).map Grid.toRows)
def box22007_9_gram2_run0 : Option (Grid 12) := box22007_9_gram2_run0Rows.map Grid.ofRows
theorem box22007_9_gram2_run0_eq : (box22007_9_gram0_right.bind (run row22007Orientation.signs 4 0x2153213032102153)) = box22007_9_gram2_run0 := by decide +kernel

theorem box22007_9_gram2_run : box22007_9_gram0_right.bind (run row22007Orientation.signs 4 0x2153213032102153) = box22007_9_gram2_run0 :=
  box22007_9_gram2_run0_eq

def box22007_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram2_run0 0 0 0 7 (168525597977532) false).map Grid.toRows)
def box22007_9_gram2_left : Option (Grid 12) := box22007_9_gram2_leftRows.map Grid.ofRows
theorem box22007_9_gram2_left_eq : splitChild? row22007Orientation.signs box22007_9_gram2_run0 0 0 0 7 (168525597977532) false = box22007_9_gram2_left := by decide +kernel

def box22007_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram2_run0 0 0 0 7 (168525597977532) true).map Grid.toRows)
def box22007_9_gram2_right : Option (Grid 12) := box22007_9_gram2_rightRows.map Grid.ofRows
theorem box22007_9_gram2_right_eq : splitChild? row22007Orientation.signs box22007_9_gram2_run0 0 0 0 7 (168525597977532) true = box22007_9_gram2_right := by decide +kernel

theorem box22007_9_gram16_run : box22007_9_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_9_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_9_gram2_right

def box22007_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram2_right 0 0 1 2 (83508573126456) false).map Grid.toRows)
def box22007_9_gram16_left : Option (Grid 12) := box22007_9_gram16_leftRows.map Grid.ofRows
theorem box22007_9_gram16_left_eq : splitChild? row22007Orientation.signs box22007_9_gram2_right 0 0 1 2 (83508573126456) false = box22007_9_gram16_left := by decide +kernel

def box22007_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram2_right 0 0 1 2 (83508573126456) true).map Grid.toRows)
def box22007_9_gram16_right : Option (Grid 12) := box22007_9_gram16_rightRows.map Grid.ofRows
theorem box22007_9_gram16_right_eq : splitChild? row22007Orientation.signs box22007_9_gram2_right 0 0 1 2 (83508573126456) true = box22007_9_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
