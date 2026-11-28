module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29675 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29675_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29675Pattern row29675Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box29675_8_start : Option (Grid 12) := box29675_8_startRows.map Grid.ofRows
theorem box29675_8_start_eq : (some (angleStart row29675Pattern row29675Cuts (206743370393976, 207112806300908))) = box29675_8_start := by decide +kernel

def box29675_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_start.bind (run row29675Orientation.signs 8 0x50212150b152b052b4915021a4702150))).map Grid.toRows)
def box29675_8_gram0_run0 : Option (Grid 12) := box29675_8_gram0_run0Rows.map Grid.ofRows
theorem box29675_8_gram0_run0_eq : (box29675_8_start.bind (run row29675Orientation.signs 8 0x50212150b152b052b4915021a4702150)) = box29675_8_gram0_run0 := by decide +kernel

theorem box29675_8_gram0_run : box29675_8_start.bind (run row29675Orientation.signs 8 0x50212150b152b052b4915021a4702150) = box29675_8_gram0_run0 :=
  box29675_8_gram0_run0_eq

def box29675_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram0_run0 0 0 1 8 (-114671920349500) false).map Grid.toRows)
def box29675_8_gram0_left : Option (Grid 12) := box29675_8_gram0_leftRows.map Grid.ofRows
theorem box29675_8_gram0_left_eq : splitChild? row29675Orientation.signs box29675_8_gram0_run0 0 0 1 8 (-114671920349500) false = box29675_8_gram0_left := by decide +kernel

def box29675_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram0_run0 0 0 1 8 (-114671920349500) true).map Grid.toRows)
def box29675_8_gram0_right : Option (Grid 12) := box29675_8_gram0_rightRows.map Grid.ofRows
theorem box29675_8_gram0_right_eq : splitChild? row29675Orientation.signs box29675_8_gram0_run0 0 0 1 8 (-114671920349500) true = box29675_8_gram0_right := by decide +kernel

theorem box29675_8_gram2_run : box29675_8_gram0_right.bind (run row29675Orientation.signs 0 0x0) = box29675_8_gram0_right :=
  run_from_zero row29675Orientation.signs 0 box29675_8_gram0_right

def box29675_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram0_right 0 0 0 8 (115467011413866) false).map Grid.toRows)
def box29675_8_gram2_left : Option (Grid 12) := box29675_8_gram2_leftRows.map Grid.ofRows
theorem box29675_8_gram2_left_eq : splitChild? row29675Orientation.signs box29675_8_gram0_right 0 0 0 8 (115467011413866) false = box29675_8_gram2_left := by decide +kernel

def box29675_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram0_right 0 0 0 8 (115467011413866) true).map Grid.toRows)
def box29675_8_gram2_right : Option (Grid 12) := box29675_8_gram2_rightRows.map Grid.ofRows
theorem box29675_8_gram2_right_eq : splitChild? row29675Orientation.signs box29675_8_gram0_right 0 0 0 8 (115467011413866) true = box29675_8_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
