module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_19_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (207297524254374, 207482242207841)))).map Grid.toRows)
def box23860_19_start : Option (Grid 12) := box23860_19_startRows.map Grid.ofRows
theorem box23860_19_start_eq : (some (angleStart row23860Pattern row23860Cuts (207297524254374, 207482242207841))) = box23860_19_start := by decide +kernel

def box23860_19_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_start.bind (run row23860Orientation.signs 2 0x21532130))).map Grid.toRows)
def box23860_19_gram0_run0 : Option (Grid 12) := box23860_19_gram0_run0Rows.map Grid.ofRows
theorem box23860_19_gram0_run0_eq : (box23860_19_start.bind (run row23860Orientation.signs 2 0x21532130)) = box23860_19_gram0_run0 := by decide +kernel

theorem box23860_19_gram0_run : box23860_19_start.bind (run row23860Orientation.signs 2 0x21532130) = box23860_19_gram0_run0 :=
  box23860_19_gram0_run0_eq

def box23860_19_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram0_run0 0 0 1 11 (114521740112293) false).map Grid.toRows)
def box23860_19_gram0_left : Option (Grid 12) := box23860_19_gram0_leftRows.map Grid.ofRows
theorem box23860_19_gram0_left_eq : splitChild? row23860Orientation.signs box23860_19_gram0_run0 0 0 1 11 (114521740112293) false = box23860_19_gram0_left := by decide +kernel

def box23860_19_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram0_run0 0 0 1 11 (114521740112293) true).map Grid.toRows)
def box23860_19_gram0_right : Option (Grid 12) := box23860_19_gram0_rightRows.map Grid.ofRows
theorem box23860_19_gram0_right_eq : splitChild? row23860Orientation.signs box23860_19_gram0_run0 0 0 1 11 (114521740112293) true = box23860_19_gram0_right := by decide +kernel

def box23860_19_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_19_gram1_run0 : Option (Grid 12) := box23860_19_gram1_run0Rows.map Grid.ofRows
theorem box23860_19_gram1_run0_eq : (box23860_19_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box23860_19_gram1_run0 := by decide +kernel

theorem box23860_19_gram1_run : box23860_19_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box23860_19_gram1_run0 :=
  box23860_19_gram1_run0_eq

def box23860_19_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram1_run0 0 0 1 11 (69191530266530) false).map Grid.toRows)
def box23860_19_gram1_left : Option (Grid 12) := box23860_19_gram1_leftRows.map Grid.ofRows
theorem box23860_19_gram1_left_eq : splitChild? row23860Orientation.signs box23860_19_gram1_run0 0 0 1 11 (69191530266530) false = box23860_19_gram1_left := by decide +kernel

def box23860_19_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram1_run0 0 0 1 11 (69191530266530) true).map Grid.toRows)
def box23860_19_gram1_right : Option (Grid 12) := box23860_19_gram1_rightRows.map Grid.ofRows
theorem box23860_19_gram1_right_eq : splitChild? row23860Orientation.signs box23860_19_gram1_run0 0 0 1 11 (69191530266530) true = box23860_19_gram1_right := by decide +kernel

theorem box23860_19_gram3_run : box23860_19_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_19_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_19_gram1_right

def box23860_19_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram1_right 0 0 0 5 (166479406082563) false).map Grid.toRows)
def box23860_19_gram3_left : Option (Grid 12) := box23860_19_gram3_leftRows.map Grid.ofRows
theorem box23860_19_gram3_left_eq : splitChild? row23860Orientation.signs box23860_19_gram1_right 0 0 0 5 (166479406082563) false = box23860_19_gram3_left := by decide +kernel

def box23860_19_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram1_right 0 0 0 5 (166479406082563) true).map Grid.toRows)
def box23860_19_gram3_right : Option (Grid 12) := box23860_19_gram3_rightRows.map Grid.ofRows
theorem box23860_19_gram3_right_eq : splitChild? row23860Orientation.signs box23860_19_gram1_right 0 0 0 5 (166479406082563) true = box23860_19_gram3_right := by decide +kernel

theorem box23860_19_gram5_run : box23860_19_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_19_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_19_gram3_right

def box23860_19_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram3_right 0 0 1 11 (91856635189411) false).map Grid.toRows)
def box23860_19_gram5_left : Option (Grid 12) := box23860_19_gram5_leftRows.map Grid.ofRows
theorem box23860_19_gram5_left_eq : splitChild? row23860Orientation.signs box23860_19_gram3_right 0 0 1 11 (91856635189411) false = box23860_19_gram5_left := by decide +kernel

def box23860_19_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram3_right 0 0 1 11 (91856635189411) true).map Grid.toRows)
def box23860_19_gram5_right : Option (Grid 12) := box23860_19_gram5_rightRows.map Grid.ofRows
theorem box23860_19_gram5_right_eq : splitChild? row23860Orientation.signs box23860_19_gram3_right 0 0 1 11 (91856635189411) true = box23860_19_gram5_right := by decide +kernel

def box23860_19_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_19_gram6_run0 : Option (Grid 12) := box23860_19_gram6_run0Rows.map Grid.ofRows
theorem box23860_19_gram6_run0_eq : (box23860_19_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_19_gram6_run0 := by decide +kernel

theorem box23860_19_gram6_run : box23860_19_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_19_gram6_run0 :=
  box23860_19_gram6_run0_eq

def box23860_19_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram6_run0 0 0 0 5 (186980824145202) false).map Grid.toRows)
def box23860_19_gram6_left : Option (Grid 12) := box23860_19_gram6_leftRows.map Grid.ofRows
theorem box23860_19_gram6_left_eq : splitChild? row23860Orientation.signs box23860_19_gram6_run0 0 0 0 5 (186980824145202) false = box23860_19_gram6_left := by decide +kernel

def box23860_19_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram6_run0 0 0 0 5 (186980824145202) true).map Grid.toRows)
def box23860_19_gram6_right : Option (Grid 12) := box23860_19_gram6_rightRows.map Grid.ofRows
theorem box23860_19_gram6_right_eq : splitChild? row23860Orientation.signs box23860_19_gram6_run0 0 0 0 5 (186980824145202) true = box23860_19_gram6_right := by decide +kernel

def box23860_19_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram6_right.bind (run row23860Orientation.signs 1 0x9530))).map Grid.toRows)
def box23860_19_gram24_run0 : Option (Grid 12) := box23860_19_gram24_run0Rows.map Grid.ofRows
theorem box23860_19_gram24_run0_eq : (box23860_19_gram6_right.bind (run row23860Orientation.signs 1 0x9530)) = box23860_19_gram24_run0 := by decide +kernel

theorem box23860_19_gram24_run : box23860_19_gram6_right.bind (run row23860Orientation.signs 1 0x9530) = box23860_19_gram24_run0 :=
  box23860_19_gram24_run0_eq

def box23860_19_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram24_run0 0 0 1 11 (80524082727970) false).map Grid.toRows)
def box23860_19_gram24_left : Option (Grid 12) := box23860_19_gram24_leftRows.map Grid.ofRows
theorem box23860_19_gram24_left_eq : splitChild? row23860Orientation.signs box23860_19_gram24_run0 0 0 1 11 (80524082727970) false = box23860_19_gram24_left := by decide +kernel

def box23860_19_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram24_run0 0 0 1 11 (80524082727970) true).map Grid.toRows)
def box23860_19_gram24_right : Option (Grid 12) := box23860_19_gram24_rightRows.map Grid.ofRows
theorem box23860_19_gram24_right_eq : splitChild? row23860Orientation.signs box23860_19_gram24_run0 0 0 1 11 (80524082727970) true = box23860_19_gram24_right := by decide +kernel

def box23860_19_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_19_gram41_run0 : Option (Grid 12) := box23860_19_gram41_run0Rows.map Grid.ofRows
theorem box23860_19_gram41_run0_eq : (box23860_19_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_19_gram41_run0 := by decide +kernel

theorem box23860_19_gram41_run : box23860_19_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_19_gram41_run0 :=
  box23860_19_gram41_run0_eq

def box23860_19_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram41_run0 0 0 0 5 (186980824145202) false).map Grid.toRows)
def box23860_19_gram41_left : Option (Grid 12) := box23860_19_gram41_leftRows.map Grid.ofRows
theorem box23860_19_gram41_left_eq : splitChild? row23860Orientation.signs box23860_19_gram41_run0 0 0 0 5 (186980824145202) false = box23860_19_gram41_left := by decide +kernel

def box23860_19_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram41_run0 0 0 0 5 (186980824145202) true).map Grid.toRows)
def box23860_19_gram41_right : Option (Grid 12) := box23860_19_gram41_rightRows.map Grid.ofRows
theorem box23860_19_gram41_right_eq : splitChild? row23860Orientation.signs box23860_19_gram41_run0 0 0 0 5 (186980824145202) true = box23860_19_gram41_right := by decide +kernel

def box23860_19_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_19_gram66_run0 : Option (Grid 12) := box23860_19_gram66_run0Rows.map Grid.ofRows
theorem box23860_19_gram66_run0_eq : (box23860_19_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_19_gram66_run0 := by decide +kernel

theorem box23860_19_gram66_run : box23860_19_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_19_gram66_run0 :=
  box23860_19_gram66_run0_eq

def box23860_19_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram66_run0 0 0 1 11 (159851949958056) false).map Grid.toRows)
def box23860_19_gram66_left : Option (Grid 12) := box23860_19_gram66_leftRows.map Grid.ofRows
theorem box23860_19_gram66_left_eq : splitChild? row23860Orientation.signs box23860_19_gram66_run0 0 0 1 11 (159851949958056) false = box23860_19_gram66_left := by decide +kernel

def box23860_19_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram66_run0 0 0 1 11 (159851949958056) true).map Grid.toRows)
def box23860_19_gram66_right : Option (Grid 12) := box23860_19_gram66_rightRows.map Grid.ofRows
theorem box23860_19_gram66_right_eq : splitChild? row23860Orientation.signs box23860_19_gram66_run0 0 0 1 11 (159851949958056) true = box23860_19_gram66_right := by decide +kernel

theorem box23860_19_gram67_run : box23860_19_gram66_left.bind (run row23860Orientation.signs 0 0x0) = box23860_19_gram66_left :=
  run_from_zero row23860Orientation.signs 0 box23860_19_gram66_left

def box23860_19_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram66_left 0 0 0 5 (166479406082563) false).map Grid.toRows)
def box23860_19_gram67_left : Option (Grid 12) := box23860_19_gram67_leftRows.map Grid.ofRows
theorem box23860_19_gram67_left_eq : splitChild? row23860Orientation.signs box23860_19_gram66_left 0 0 0 5 (166479406082563) false = box23860_19_gram67_left := by decide +kernel

def box23860_19_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram66_left 0 0 0 5 (166479406082563) true).map Grid.toRows)
def box23860_19_gram67_right : Option (Grid 12) := box23860_19_gram67_rightRows.map Grid.ofRows
theorem box23860_19_gram67_right_eq : splitChild? row23860Orientation.signs box23860_19_gram66_left 0 0 0 5 (166479406082563) true = box23860_19_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
