module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_18_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (207112806300908, 207297524254374)))).map Grid.toRows)
def box23860_18_start : Option (Grid 12) := box23860_18_startRows.map Grid.ofRows
theorem box23860_18_start_eq : (some (angleStart row23860Pattern row23860Cuts (207112806300908, 207297524254374))) = box23860_18_start := by decide +kernel

def box23860_18_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_start.bind (run row23860Orientation.signs 4 0x2153213032102153))).map Grid.toRows)
def box23860_18_gram0_run0 : Option (Grid 12) := box23860_18_gram0_run0Rows.map Grid.ofRows
theorem box23860_18_gram0_run0_eq : (box23860_18_start.bind (run row23860Orientation.signs 4 0x2153213032102153)) = box23860_18_gram0_run0 := by decide +kernel

theorem box23860_18_gram0_run : box23860_18_start.bind (run row23860Orientation.signs 4 0x2153213032102153) = box23860_18_gram0_run0 :=
  box23860_18_gram0_run0_eq

def box23860_18_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram0_run0 0 0 1 11 (114475417557182) false).map Grid.toRows)
def box23860_18_gram0_left : Option (Grid 12) := box23860_18_gram0_leftRows.map Grid.ofRows
theorem box23860_18_gram0_left_eq : splitChild? row23860Orientation.signs box23860_18_gram0_run0 0 0 1 11 (114475417557182) false = box23860_18_gram0_left := by decide +kernel

def box23860_18_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram0_run0 0 0 1 11 (114475417557182) true).map Grid.toRows)
def box23860_18_gram0_right : Option (Grid 12) := box23860_18_gram0_rightRows.map Grid.ofRows
theorem box23860_18_gram0_right_eq : splitChild? row23860Orientation.signs box23860_18_gram0_run0 0 0 1 11 (114475417557182) true = box23860_18_gram0_right := by decide +kernel

def box23860_18_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_18_gram1_run0 : Option (Grid 12) := box23860_18_gram1_run0Rows.map Grid.ofRows
theorem box23860_18_gram1_run0_eq : (box23860_18_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box23860_18_gram1_run0 := by decide +kernel

theorem box23860_18_gram1_run : box23860_18_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box23860_18_gram1_run0 :=
  box23860_18_gram1_run0_eq

def box23860_18_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram1_run0 0 0 1 11 (68896412209548) false).map Grid.toRows)
def box23860_18_gram1_left : Option (Grid 12) := box23860_18_gram1_leftRows.map Grid.ofRows
theorem box23860_18_gram1_left_eq : splitChild? row23860Orientation.signs box23860_18_gram1_run0 0 0 1 11 (68896412209548) false = box23860_18_gram1_left := by decide +kernel

def box23860_18_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram1_run0 0 0 1 11 (68896412209548) true).map Grid.toRows)
def box23860_18_gram1_right : Option (Grid 12) := box23860_18_gram1_rightRows.map Grid.ofRows
theorem box23860_18_gram1_right_eq : splitChild? row23860Orientation.signs box23860_18_gram1_run0 0 0 1 11 (68896412209548) true = box23860_18_gram1_right := by decide +kernel

theorem box23860_18_gram3_run : box23860_18_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_18_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_18_gram1_right

def box23860_18_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram1_right 0 0 0 5 (166276182625617) false).map Grid.toRows)
def box23860_18_gram3_left : Option (Grid 12) := box23860_18_gram3_leftRows.map Grid.ofRows
theorem box23860_18_gram3_left_eq : splitChild? row23860Orientation.signs box23860_18_gram1_right 0 0 0 5 (166276182625617) false = box23860_18_gram3_left := by decide +kernel

def box23860_18_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram1_right 0 0 0 5 (166276182625617) true).map Grid.toRows)
def box23860_18_gram3_right : Option (Grid 12) := box23860_18_gram3_rightRows.map Grid.ofRows
theorem box23860_18_gram3_right_eq : splitChild? row23860Orientation.signs box23860_18_gram1_right 0 0 0 5 (166276182625617) true = box23860_18_gram3_right := by decide +kernel

theorem box23860_18_gram5_run : box23860_18_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_18_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_18_gram3_right

def box23860_18_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram3_right 0 0 1 11 (91685914883365) false).map Grid.toRows)
def box23860_18_gram5_left : Option (Grid 12) := box23860_18_gram5_leftRows.map Grid.ofRows
theorem box23860_18_gram5_left_eq : splitChild? row23860Orientation.signs box23860_18_gram3_right 0 0 1 11 (91685914883365) false = box23860_18_gram5_left := by decide +kernel

def box23860_18_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram3_right 0 0 1 11 (91685914883365) true).map Grid.toRows)
def box23860_18_gram5_right : Option (Grid 12) := box23860_18_gram5_rightRows.map Grid.ofRows
theorem box23860_18_gram5_right_eq : splitChild? row23860Orientation.signs box23860_18_gram3_right 0 0 1 11 (91685914883365) true = box23860_18_gram5_right := by decide +kernel

def box23860_18_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_18_gram6_run0 : Option (Grid 12) := box23860_18_gram6_run0Rows.map Grid.ofRows
theorem box23860_18_gram6_run0_eq : (box23860_18_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_18_gram6_run0 := by decide +kernel

theorem box23860_18_gram6_run : box23860_18_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_18_gram6_run0 :=
  box23860_18_gram6_run0_eq

def box23860_18_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram6_run0 0 0 0 5 (186786853439995) false).map Grid.toRows)
def box23860_18_gram6_left : Option (Grid 12) := box23860_18_gram6_leftRows.map Grid.ofRows
theorem box23860_18_gram6_left_eq : splitChild? row23860Orientation.signs box23860_18_gram6_run0 0 0 0 5 (186786853439995) false = box23860_18_gram6_left := by decide +kernel

def box23860_18_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram6_run0 0 0 0 5 (186786853439995) true).map Grid.toRows)
def box23860_18_gram6_right : Option (Grid 12) := box23860_18_gram6_rightRows.map Grid.ofRows
theorem box23860_18_gram6_right_eq : splitChild? row23860Orientation.signs box23860_18_gram6_run0 0 0 0 5 (186786853439995) true = box23860_18_gram6_right := by decide +kernel

def box23860_18_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_18_gram37_run0 : Option (Grid 12) := box23860_18_gram37_run0Rows.map Grid.ofRows
theorem box23860_18_gram37_run0_eq : (box23860_18_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_18_gram37_run0 := by decide +kernel

theorem box23860_18_gram37_run : box23860_18_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_18_gram37_run0 :=
  box23860_18_gram37_run0_eq

def box23860_18_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram37_run0 0 0 0 5 (186786853439995) false).map Grid.toRows)
def box23860_18_gram37_left : Option (Grid 12) := box23860_18_gram37_leftRows.map Grid.ofRows
theorem box23860_18_gram37_left_eq : splitChild? row23860Orientation.signs box23860_18_gram37_run0 0 0 0 5 (186786853439995) false = box23860_18_gram37_left := by decide +kernel

def box23860_18_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram37_run0 0 0 0 5 (186786853439995) true).map Grid.toRows)
def box23860_18_gram37_right : Option (Grid 12) := box23860_18_gram37_rightRows.map Grid.ofRows
theorem box23860_18_gram37_right_eq : splitChild? row23860Orientation.signs box23860_18_gram37_run0 0 0 0 5 (186786853439995) true = box23860_18_gram37_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
