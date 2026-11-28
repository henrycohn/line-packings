module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box12133_3_start : Option (Grid 12) := box12133_3_startRows.map Grid.ofRows
theorem box12133_3_start_eq : (some (angleStart row12133Pattern row12133Cuts (204896190859312, 205265626766245))) = box12133_3_start := by decide +kernel

def box12133_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9b083b1732130))).map Grid.toRows)
def box12133_3_gram0_run0 : Option (Grid 12) := box12133_3_gram0_run0Rows.map Grid.ofRows
theorem box12133_3_gram0_run0_eq : (box12133_3_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9b083b1732130)) = box12133_3_gram0_run0 := by decide +kernel

theorem box12133_3_gram0_run : box12133_3_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9b083b1732130) = box12133_3_gram0_run0 :=
  box12133_3_gram0_run0_eq

def box12133_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram0_run0 0 0 1 10 (111046945961443) false).map Grid.toRows)
def box12133_3_gram0_left : Option (Grid 12) := box12133_3_gram0_leftRows.map Grid.ofRows
theorem box12133_3_gram0_left_eq : splitChild? row12133Orientation.signs box12133_3_gram0_run0 0 0 1 10 (111046945961443) false = box12133_3_gram0_left := by decide +kernel

def box12133_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram0_run0 0 0 1 10 (111046945961443) true).map Grid.toRows)
def box12133_3_gram0_right : Option (Grid 12) := box12133_3_gram0_rightRows.map Grid.ofRows
theorem box12133_3_gram0_right_eq : splitChild? row12133Orientation.signs box12133_3_gram0_run0 0 0 1 10 (111046945961443) true = box12133_3_gram0_right := by decide +kernel

theorem box12133_3_gram1_run : box12133_3_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram0_left

def box12133_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram0_left 0 0 1 8 (113378073571005) false).map Grid.toRows)
def box12133_3_gram1_left : Option (Grid 12) := box12133_3_gram1_leftRows.map Grid.ofRows
theorem box12133_3_gram1_left_eq : splitChild? row12133Orientation.signs box12133_3_gram0_left 0 0 1 8 (113378073571005) false = box12133_3_gram1_left := by decide +kernel

def box12133_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram0_left 0 0 1 8 (113378073571005) true).map Grid.toRows)
def box12133_3_gram1_right : Option (Grid 12) := box12133_3_gram1_rightRows.map Grid.ofRows
theorem box12133_3_gram1_right_eq : splitChild? row12133Orientation.signs box12133_3_gram0_left 0 0 1 8 (113378073571005) true = box12133_3_gram1_right := by decide +kernel

theorem box12133_3_gram2_run : box12133_3_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram1_left

def box12133_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram1_left 0 0 4 8 (95205771870564) false).map Grid.toRows)
def box12133_3_gram2_left : Option (Grid 12) := box12133_3_gram2_leftRows.map Grid.ofRows
theorem box12133_3_gram2_left_eq : splitChild? row12133Orientation.signs box12133_3_gram1_left 0 0 4 8 (95205771870564) false = box12133_3_gram2_left := by decide +kernel

def box12133_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram1_left 0 0 4 8 (95205771870564) true).map Grid.toRows)
def box12133_3_gram2_right : Option (Grid 12) := box12133_3_gram2_rightRows.map Grid.ofRows
theorem box12133_3_gram2_right_eq : splitChild? row12133Orientation.signs box12133_3_gram1_left 0 0 4 8 (95205771870564) true = box12133_3_gram2_right := by decide +kernel

def box12133_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_3_gram3_run0 : Option (Grid 12) := box12133_3_gram3_run0Rows.map Grid.ofRows
theorem box12133_3_gram3_run0_eq : (box12133_3_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_3_gram3_run0 := by decide +kernel

theorem box12133_3_gram3_run : box12133_3_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_3_gram3_run0 :=
  box12133_3_gram3_run0_eq

def box12133_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram3_run0 0 0 1 10 (63937605559042) false).map Grid.toRows)
def box12133_3_gram3_left : Option (Grid 12) := box12133_3_gram3_leftRows.map Grid.ofRows
theorem box12133_3_gram3_left_eq : splitChild? row12133Orientation.signs box12133_3_gram3_run0 0 0 1 10 (63937605559042) false = box12133_3_gram3_left := by decide +kernel

def box12133_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram3_run0 0 0 1 10 (63937605559042) true).map Grid.toRows)
def box12133_3_gram3_right : Option (Grid 12) := box12133_3_gram3_rightRows.map Grid.ofRows
theorem box12133_3_gram3_right_eq : splitChild? row12133Orientation.signs box12133_3_gram3_run0 0 0 1 10 (63937605559042) true = box12133_3_gram3_right := by decide +kernel

theorem box12133_3_gram59_run : box12133_3_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram1_right

def box12133_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram1_right 0 0 4 8 (95205771870564) false).map Grid.toRows)
def box12133_3_gram59_left : Option (Grid 12) := box12133_3_gram59_leftRows.map Grid.ofRows
theorem box12133_3_gram59_left_eq : splitChild? row12133Orientation.signs box12133_3_gram1_right 0 0 4 8 (95205771870564) false = box12133_3_gram59_left := by decide +kernel

def box12133_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram1_right 0 0 4 8 (95205771870564) true).map Grid.toRows)
def box12133_3_gram59_right : Option (Grid 12) := box12133_3_gram59_rightRows.map Grid.ofRows
theorem box12133_3_gram59_right_eq : splitChild? row12133Orientation.signs box12133_3_gram1_right 0 0 4 8 (95205771870564) true = box12133_3_gram59_right := by decide +kernel

theorem box12133_3_gram60_run : box12133_3_gram59_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram59_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram59_left

def box12133_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram59_left 0 0 1 10 (63937605559042) false).map Grid.toRows)
def box12133_3_gram60_left : Option (Grid 12) := box12133_3_gram60_leftRows.map Grid.ofRows
theorem box12133_3_gram60_left_eq : splitChild? row12133Orientation.signs box12133_3_gram59_left 0 0 1 10 (63937605559042) false = box12133_3_gram60_left := by decide +kernel

def box12133_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram59_left 0 0 1 10 (63937605559042) true).map Grid.toRows)
def box12133_3_gram60_right : Option (Grid 12) := box12133_3_gram60_rightRows.map Grid.ofRows
theorem box12133_3_gram60_right_eq : splitChild? row12133Orientation.signs box12133_3_gram59_left 0 0 1 10 (63937605559042) true = box12133_3_gram60_right := by decide +kernel

theorem box12133_3_gram61_run : box12133_3_gram60_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram60_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram60_left

def box12133_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram60_left 0 0 1 8 (159321850168625) false).map Grid.toRows)
def box12133_3_gram61_left : Option (Grid 12) := box12133_3_gram61_leftRows.map Grid.ofRows
theorem box12133_3_gram61_left_eq : splitChild? row12133Orientation.signs box12133_3_gram60_left 0 0 1 8 (159321850168625) false = box12133_3_gram61_left := by decide +kernel

def box12133_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram60_left 0 0 1 8 (159321850168625) true).map Grid.toRows)
def box12133_3_gram61_right : Option (Grid 12) := box12133_3_gram61_rightRows.map Grid.ofRows
theorem box12133_3_gram61_right_eq : splitChild? row12133Orientation.signs box12133_3_gram60_left 0 0 1 8 (159321850168625) true = box12133_3_gram61_right := by decide +kernel

def box12133_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_3_gram160_run0 : Option (Grid 12) := box12133_3_gram160_run0Rows.map Grid.ofRows
theorem box12133_3_gram160_run0_eq : (box12133_3_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_3_gram160_run0 := by decide +kernel

theorem box12133_3_gram160_run : box12133_3_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_3_gram160_run0 :=
  box12133_3_gram160_run0_eq

def box12133_3_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_run0 0 0 1 8 (113378073571005) false).map Grid.toRows)
def box12133_3_gram160_left : Option (Grid 12) := box12133_3_gram160_leftRows.map Grid.ofRows
theorem box12133_3_gram160_left_eq : splitChild? row12133Orientation.signs box12133_3_gram160_run0 0 0 1 8 (113378073571005) false = box12133_3_gram160_left := by decide +kernel

def box12133_3_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_run0 0 0 1 8 (113378073571005) true).map Grid.toRows)
def box12133_3_gram160_right : Option (Grid 12) := box12133_3_gram160_rightRows.map Grid.ofRows
theorem box12133_3_gram160_right_eq : splitChild? row12133Orientation.signs box12133_3_gram160_run0 0 0 1 8 (113378073571005) true = box12133_3_gram160_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
