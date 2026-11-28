module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27658_3_start : Option (Grid 12) := box27658_3_startRows.map Grid.ofRows
theorem box27658_3_start_eq : (some (angleStart row27658Pattern row27658Cuts (204896190859312, 205265626766245))) = box27658_3_start := by decide +kernel

def box27658_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_start.bind (run row27658Orientation.signs 5 0x32102150b18476536152))).map Grid.toRows)
def box27658_3_gram0_run0 : Option (Grid 12) := box27658_3_gram0_run0Rows.map Grid.ofRows
theorem box27658_3_gram0_run0_eq : (box27658_3_start.bind (run row27658Orientation.signs 5 0x32102150b18476536152)) = box27658_3_gram0_run0 := by decide +kernel

theorem box27658_3_gram0_run : box27658_3_start.bind (run row27658Orientation.signs 5 0x32102150b18476536152) = box27658_3_gram0_run0 :=
  box27658_3_gram0_run0_eq

def box27658_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
def box27658_3_gram0_left : Option (Grid 12) := box27658_3_gram0_leftRows.map Grid.ofRows
theorem box27658_3_gram0_left_eq : splitChild? row27658Orientation.signs box27658_3_gram0_run0 0 0 0 7 (111046945961443) false = box27658_3_gram0_left := by decide +kernel

def box27658_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
def box27658_3_gram0_right : Option (Grid 12) := box27658_3_gram0_rightRows.map Grid.ofRows
theorem box27658_3_gram0_right_eq : splitChild? row27658Orientation.signs box27658_3_gram0_run0 0 0 0 7 (111046945961443) true = box27658_3_gram0_right := by decide +kernel

theorem box27658_3_gram1_run : box27658_3_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram0_left

def box27658_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_left 0 0 1 7 (-103844435703002) false).map Grid.toRows)
def box27658_3_gram1_left : Option (Grid 12) := box27658_3_gram1_leftRows.map Grid.ofRows
theorem box27658_3_gram1_left_eq : splitChild? row27658Orientation.signs box27658_3_gram0_left 0 0 1 7 (-103844435703002) false = box27658_3_gram1_left := by decide +kernel

def box27658_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_left 0 0 1 7 (-103844435703002) true).map Grid.toRows)
def box27658_3_gram1_right : Option (Grid 12) := box27658_3_gram1_rightRows.map Grid.ofRows
theorem box27658_3_gram1_right_eq : splitChild? row27658Orientation.signs box27658_3_gram0_left 0 0 1 7 (-103844435703002) true = box27658_3_gram1_right := by decide +kernel

theorem box27658_3_gram2_run : box27658_3_gram1_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram1_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram1_left

def box27658_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram1_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
def box27658_3_gram2_left : Option (Grid 12) := box27658_3_gram2_leftRows.map Grid.ofRows
theorem box27658_3_gram2_left_eq : splitChild? row27658Orientation.signs box27658_3_gram1_left 0 0 0 7 (63937605559042) false = box27658_3_gram2_left := by decide +kernel

def box27658_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram1_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
def box27658_3_gram2_right : Option (Grid 12) := box27658_3_gram2_rightRows.map Grid.ofRows
theorem box27658_3_gram2_right_eq : splitChild? row27658Orientation.signs box27658_3_gram1_left 0 0 0 7 (63937605559042) true = box27658_3_gram2_right := by decide +kernel

def box27658_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram2_right.bind (run row27658Orientation.signs 2 0x80717130))).map Grid.toRows)
def box27658_3_gram18_run0 : Option (Grid 12) := box27658_3_gram18_run0Rows.map Grid.ofRows
theorem box27658_3_gram18_run0_eq : (box27658_3_gram2_right.bind (run row27658Orientation.signs 2 0x80717130)) = box27658_3_gram18_run0 := by decide +kernel

theorem box27658_3_gram18_run : box27658_3_gram2_right.bind (run row27658Orientation.signs 2 0x80717130) = box27658_3_gram18_run0 :=
  box27658_3_gram18_run0_eq

def box27658_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram18_run0 0 0 1 7 (-128061894460295) false).map Grid.toRows)
def box27658_3_gram18_left : Option (Grid 12) := box27658_3_gram18_leftRows.map Grid.ofRows
theorem box27658_3_gram18_left_eq : splitChild? row27658Orientation.signs box27658_3_gram18_run0 0 0 1 7 (-128061894460295) false = box27658_3_gram18_left := by decide +kernel

def box27658_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram18_run0 0 0 1 7 (-128061894460295) true).map Grid.toRows)
def box27658_3_gram18_right : Option (Grid 12) := box27658_3_gram18_rightRows.map Grid.ofRows
theorem box27658_3_gram18_right_eq : splitChild? row27658Orientation.signs box27658_3_gram18_run0 0 0 1 7 (-128061894460295) true = box27658_3_gram18_right := by decide +kernel

def box27658_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram18_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_3_gram24_run0 : Option (Grid 12) := box27658_3_gram24_run0Rows.map Grid.ofRows
theorem box27658_3_gram24_run0_eq : (box27658_3_gram18_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_3_gram24_run0 := by decide +kernel

theorem box27658_3_gram24_run : box27658_3_gram18_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_3_gram24_run0 :=
  box27658_3_gram24_run0_eq

def box27658_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram24_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
def box27658_3_gram24_left : Option (Grid 12) := box27658_3_gram24_leftRows.map Grid.ofRows
theorem box27658_3_gram24_left_eq : splitChild? row27658Orientation.signs box27658_3_gram24_run0 0 0 0 7 (87492275760242) false = box27658_3_gram24_left := by decide +kernel

def box27658_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram24_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
def box27658_3_gram24_right : Option (Grid 12) := box27658_3_gram24_rightRows.map Grid.ofRows
theorem box27658_3_gram24_right_eq : splitChild? row27658Orientation.signs box27658_3_gram24_run0 0 0 0 7 (87492275760242) true = box27658_3_gram24_right := by decide +kernel

theorem box27658_3_gram51_run : box27658_3_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram1_right

def box27658_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram1_right 0 0 0 7 (63937605559042) false).map Grid.toRows)
def box27658_3_gram51_left : Option (Grid 12) := box27658_3_gram51_leftRows.map Grid.ofRows
theorem box27658_3_gram51_left_eq : splitChild? row27658Orientation.signs box27658_3_gram1_right 0 0 0 7 (63937605559042) false = box27658_3_gram51_left := by decide +kernel

def box27658_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram1_right 0 0 0 7 (63937605559042) true).map Grid.toRows)
def box27658_3_gram51_right : Option (Grid 12) := box27658_3_gram51_rightRows.map Grid.ofRows
theorem box27658_3_gram51_right_eq : splitChild? row27658Orientation.signs box27658_3_gram1_right 0 0 0 7 (63937605559042) true = box27658_3_gram51_right := by decide +kernel

theorem box27658_3_gram53_run : box27658_3_gram51_right.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram51_right :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram51_right

def box27658_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram51_right 0 0 1 7 (-60336350429822) false).map Grid.toRows)
def box27658_3_gram53_left : Option (Grid 12) := box27658_3_gram53_leftRows.map Grid.ofRows
theorem box27658_3_gram53_left_eq : splitChild? row27658Orientation.signs box27658_3_gram51_right 0 0 1 7 (-60336350429822) false = box27658_3_gram53_left := by decide +kernel

def box27658_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram51_right 0 0 1 7 (-60336350429822) true).map Grid.toRows)
def box27658_3_gram53_right : Option (Grid 12) := box27658_3_gram53_rightRows.map Grid.ofRows
theorem box27658_3_gram53_right_eq : splitChild? row27658Orientation.signs box27658_3_gram51_right 0 0 1 7 (-60336350429822) true = box27658_3_gram53_right := by decide +kernel

def box27658_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram53_left.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_3_gram54_run0 : Option (Grid 12) := box27658_3_gram54_run0Rows.map Grid.ofRows
theorem box27658_3_gram54_run0_eq : (box27658_3_gram53_left.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_3_gram54_run0 := by decide +kernel

theorem box27658_3_gram54_run : box27658_3_gram53_left.bind (run row27658Orientation.signs 2 0x85415471) = box27658_3_gram54_run0 :=
  box27658_3_gram54_run0_eq

def box27658_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram54_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
def box27658_3_gram54_left : Option (Grid 12) := box27658_3_gram54_leftRows.map Grid.ofRows
theorem box27658_3_gram54_left_eq : splitChild? row27658Orientation.signs box27658_3_gram54_run0 0 0 0 7 (87492275760242) false = box27658_3_gram54_left := by decide +kernel

def box27658_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram54_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
def box27658_3_gram54_right : Option (Grid 12) := box27658_3_gram54_rightRows.map Grid.ofRows
theorem box27658_3_gram54_right_eq : splitChild? row27658Orientation.signs box27658_3_gram54_run0 0 0 0 7 (87492275760242) true = box27658_3_gram54_right := by decide +kernel

theorem box27658_3_gram62_run : box27658_3_gram54_right.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram54_right :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram54_right

def box27658_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram54_right 0 0 1 7 (-82090393066412) false).map Grid.toRows)
def box27658_3_gram62_left : Option (Grid 12) := box27658_3_gram62_leftRows.map Grid.ofRows
theorem box27658_3_gram62_left_eq : splitChild? row27658Orientation.signs box27658_3_gram54_right 0 0 1 7 (-82090393066412) false = box27658_3_gram62_left := by decide +kernel

def box27658_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram54_right 0 0 1 7 (-82090393066412) true).map Grid.toRows)
def box27658_3_gram62_right : Option (Grid 12) := box27658_3_gram62_rightRows.map Grid.ofRows
theorem box27658_3_gram62_right_eq : splitChild? row27658Orientation.signs box27658_3_gram54_right 0 0 1 7 (-82090393066412) true = box27658_3_gram62_right := by decide +kernel

theorem box27658_3_gram94_run : box27658_3_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram0_right

def box27658_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_right 0 0 1 7 (-77195144695124) false).map Grid.toRows)
def box27658_3_gram94_left : Option (Grid 12) := box27658_3_gram94_leftRows.map Grid.ofRows
theorem box27658_3_gram94_left_eq : splitChild? row27658Orientation.signs box27658_3_gram0_right 0 0 1 7 (-77195144695124) false = box27658_3_gram94_left := by decide +kernel

def box27658_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram0_right 0 0 1 7 (-77195144695124) true).map Grid.toRows)
def box27658_3_gram94_right : Option (Grid 12) := box27658_3_gram94_rightRows.map Grid.ofRows
theorem box27658_3_gram94_right_eq : splitChild? row27658Orientation.signs box27658_3_gram0_right 0 0 1 7 (-77195144695124) true = box27658_3_gram94_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
