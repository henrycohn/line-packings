module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30312_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30312_14_start : Option (Grid 12) := box30312_14_startRows.map Grid.ofRows
theorem box30312_14_start_eq : (some (angleStart row30312Pattern row30312Cuts (208959985835573, 209329421742506))) = box30312_14_start := by decide +kernel

def box30312_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175))).map Grid.toRows)
def box30312_14_gram0_run0 : Option (Grid 12) := box30312_14_gram0_run0Rows.map Grid.ofRows
theorem box30312_14_gram0_run0_eq : (box30312_14_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175)) = box30312_14_gram0_run0 := by decide +kernel

theorem box30312_14_gram0_run : box30312_14_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175) = box30312_14_gram0_run0 :=
  box30312_14_gram0_run0_eq

def box30312_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram0_run0 0 0 1 6 (47474794945035) false).map Grid.toRows)
def box30312_14_gram0_left : Option (Grid 12) := box30312_14_gram0_leftRows.map Grid.ofRows
theorem box30312_14_gram0_left_eq : splitChild? row30312Orientation.signs box30312_14_gram0_run0 0 0 1 6 (47474794945035) false = box30312_14_gram0_left := by decide +kernel

def box30312_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram0_run0 0 0 1 6 (47474794945035) true).map Grid.toRows)
def box30312_14_gram0_right : Option (Grid 12) := box30312_14_gram0_rightRows.map Grid.ofRows
theorem box30312_14_gram0_right_eq : splitChild? row30312Orientation.signs box30312_14_gram0_run0 0 0 1 6 (47474794945035) true = box30312_14_gram0_right := by decide +kernel

theorem box30312_14_gram1_run : box30312_14_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_14_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_14_gram0_left

def box30312_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram0_left 0 0 5 11 (-114015544846834) false).map Grid.toRows)
def box30312_14_gram1_left : Option (Grid 12) := box30312_14_gram1_leftRows.map Grid.ofRows
theorem box30312_14_gram1_left_eq : splitChild? row30312Orientation.signs box30312_14_gram0_left 0 0 5 11 (-114015544846834) false = box30312_14_gram1_left := by decide +kernel

def box30312_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram0_left 0 0 5 11 (-114015544846834) true).map Grid.toRows)
def box30312_14_gram1_right : Option (Grid 12) := box30312_14_gram1_rightRows.map Grid.ofRows
theorem box30312_14_gram1_right_eq : splitChild? row30312Orientation.signs box30312_14_gram0_left 0 0 5 11 (-114015544846834) true = box30312_14_gram1_right := by decide +kernel

theorem box30312_14_gram3_run : box30312_14_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_14_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_14_gram1_right

def box30312_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram1_right 0 0 1 6 (-20306189858524) false).map Grid.toRows)
def box30312_14_gram3_left : Option (Grid 12) := box30312_14_gram3_leftRows.map Grid.ofRows
theorem box30312_14_gram3_left_eq : splitChild? row30312Orientation.signs box30312_14_gram1_right 0 0 1 6 (-20306189858524) false = box30312_14_gram3_left := by decide +kernel

def box30312_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram1_right 0 0 1 6 (-20306189858524) true).map Grid.toRows)
def box30312_14_gram3_right : Option (Grid 12) := box30312_14_gram3_rightRows.map Grid.ofRows
theorem box30312_14_gram3_right_eq : splitChild? row30312Orientation.signs box30312_14_gram1_right 0 0 1 6 (-20306189858524) true = box30312_14_gram3_right := by decide +kernel

def box30312_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram3_right.bind (run row30312Orientation.signs 1 0x3270))).map Grid.toRows)
def box30312_14_gram9_run0 : Option (Grid 12) := box30312_14_gram9_run0Rows.map Grid.ofRows
theorem box30312_14_gram9_run0_eq : (box30312_14_gram3_right.bind (run row30312Orientation.signs 1 0x3270)) = box30312_14_gram9_run0 := by decide +kernel

theorem box30312_14_gram9_run : box30312_14_gram3_right.bind (run row30312Orientation.signs 1 0x3270) = box30312_14_gram9_run0 :=
  box30312_14_gram9_run0_eq

def box30312_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram9_run0 0 0 5 6 (82977267304374) false).map Grid.toRows)
def box30312_14_gram9_left : Option (Grid 12) := box30312_14_gram9_leftRows.map Grid.ofRows
theorem box30312_14_gram9_left_eq : splitChild? row30312Orientation.signs box30312_14_gram9_run0 0 0 5 6 (82977267304374) false = box30312_14_gram9_left := by decide +kernel

def box30312_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram9_run0 0 0 5 6 (82977267304374) true).map Grid.toRows)
def box30312_14_gram9_right : Option (Grid 12) := box30312_14_gram9_rightRows.map Grid.ofRows
theorem box30312_14_gram9_right_eq : splitChild? row30312Orientation.signs box30312_14_gram9_run0 0 0 5 6 (82977267304374) true = box30312_14_gram9_right := by decide +kernel

def box30312_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram9_left.bind (run row30312Orientation.signs 14 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a2a062a265))).map Grid.toRows)
def box30312_14_gram10_run0 : Option (Grid 12) := box30312_14_gram10_run0Rows.map Grid.ofRows
theorem box30312_14_gram10_run0_eq : (box30312_14_gram9_left.bind (run row30312Orientation.signs 14 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a2a062a265)) = box30312_14_gram10_run0 := by decide +kernel

theorem box30312_14_gram10_run : box30312_14_gram9_left.bind (run row30312Orientation.signs 14 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a2a062a265) = box30312_14_gram10_run0 :=
  box30312_14_gram10_run0_eq

def box30312_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram10_run0 0 0 5 11 (-71396953552772) false).map Grid.toRows)
def box30312_14_gram10_left : Option (Grid 12) := box30312_14_gram10_leftRows.map Grid.ofRows
theorem box30312_14_gram10_left_eq : splitChild? row30312Orientation.signs box30312_14_gram10_run0 0 0 5 11 (-71396953552772) false = box30312_14_gram10_left := by decide +kernel

def box30312_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram10_run0 0 0 5 11 (-71396953552772) true).map Grid.toRows)
def box30312_14_gram10_right : Option (Grid 12) := box30312_14_gram10_rightRows.map Grid.ofRows
theorem box30312_14_gram10_right_eq : splitChild? row30312Orientation.signs box30312_14_gram10_run0 0 0 5 11 (-71396953552772) true = box30312_14_gram10_right := by decide +kernel

def box30312_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
def box30312_14_gram11_run0 : Option (Grid 12) := box30312_14_gram11_run0Rows.map Grid.ofRows
theorem box30312_14_gram11_run0_eq : (box30312_14_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_14_gram11_run0 := by decide +kernel

theorem box30312_14_gram11_run : box30312_14_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_14_gram11_run0 :=
  box30312_14_gram11_run0_eq

def box30312_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram11_run0 0 0 1 6 (13584302543255) false).map Grid.toRows)
def box30312_14_gram11_left : Option (Grid 12) := box30312_14_gram11_leftRows.map Grid.ofRows
theorem box30312_14_gram11_left_eq : splitChild? row30312Orientation.signs box30312_14_gram11_run0 0 0 1 6 (13584302543255) false = box30312_14_gram11_left := by decide +kernel

def box30312_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram11_run0 0 0 1 6 (13584302543255) true).map Grid.toRows)
def box30312_14_gram11_right : Option (Grid 12) := box30312_14_gram11_rightRows.map Grid.ofRows
theorem box30312_14_gram11_right_eq : splitChild? row30312Orientation.signs box30312_14_gram11_run0 0 0 1 6 (13584302543255) true = box30312_14_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
