module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (205819780626643, 206004498580110)))).map Grid.toRows)
def box12112_11_start : Option (Grid 12) := box12112_11_startRows.map Grid.ofRows
theorem box12112_11_start_eq : (some (angleStart row12112Pattern row12112Cuts (205819780626643, 206004498580110))) = box12112_11_start := by decide +kernel

def box12112_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_start.bind (run row12112Orientation.signs 2 0xb3874031))).map Grid.toRows)
def box12112_11_gram0_run0 : Option (Grid 12) := box12112_11_gram0_run0Rows.map Grid.ofRows
theorem box12112_11_gram0_run0_eq : (box12112_11_start.bind (run row12112Orientation.signs 2 0xb3874031)) = box12112_11_gram0_run0 := by decide +kernel

theorem box12112_11_gram0_run : box12112_11_start.bind (run row12112Orientation.signs 2 0xb3874031) = box12112_11_gram0_run0 :=
  box12112_11_gram0_run0_eq

def box12112_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_run0 0 0 3 6 (13879577068540) false).map Grid.toRows)
def box12112_11_gram0_left : Option (Grid 12) := box12112_11_gram0_leftRows.map Grid.ofRows
theorem box12112_11_gram0_left_eq : splitChild? row12112Orientation.signs box12112_11_gram0_run0 0 0 3 6 (13879577068540) false = box12112_11_gram0_left := by decide +kernel

def box12112_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_run0 0 0 3 6 (13879577068540) true).map Grid.toRows)
def box12112_11_gram0_right : Option (Grid 12) := box12112_11_gram0_rightRows.map Grid.ofRows
theorem box12112_11_gram0_right_eq : splitChild? row12112Orientation.signs box12112_11_gram0_run0 0 0 3 6 (13879577068540) true = box12112_11_gram0_right := by decide +kernel

theorem box12112_11_gram1_run : box12112_11_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram0_left

def box12112_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_left 0 0 3 6 (-82182883687245) false).map Grid.toRows)
def box12112_11_gram1_left : Option (Grid 12) := box12112_11_gram1_leftRows.map Grid.ofRows
theorem box12112_11_gram1_left_eq : splitChild? row12112Orientation.signs box12112_11_gram0_left 0 0 3 6 (-82182883687245) false = box12112_11_gram1_left := by decide +kernel

def box12112_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_left 0 0 3 6 (-82182883687245) true).map Grid.toRows)
def box12112_11_gram1_right : Option (Grid 12) := box12112_11_gram1_rightRows.map Grid.ofRows
theorem box12112_11_gram1_right_eq : splitChild? row12112Orientation.signs box12112_11_gram0_left 0 0 3 6 (-82182883687245) true = box12112_11_gram1_right := by decide +kernel

theorem box12112_11_gram59_run : box12112_11_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram1_right

def box12112_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram1_right 0 0 2 8 (-112764043649813) false).map Grid.toRows)
def box12112_11_gram59_left : Option (Grid 12) := box12112_11_gram59_leftRows.map Grid.ofRows
theorem box12112_11_gram59_left_eq : splitChild? row12112Orientation.signs box12112_11_gram1_right 0 0 2 8 (-112764043649813) false = box12112_11_gram59_left := by decide +kernel

def box12112_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram1_right 0 0 2 8 (-112764043649813) true).map Grid.toRows)
def box12112_11_gram59_right : Option (Grid 12) := box12112_11_gram59_rightRows.map Grid.ofRows
theorem box12112_11_gram59_right_eq : splitChild? row12112Orientation.signs box12112_11_gram1_right 0 0 2 8 (-112764043649813) true = box12112_11_gram59_right := by decide +kernel

def box12112_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram59_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_11_gram60_run0 : Option (Grid 12) := box12112_11_gram60_run0Rows.map Grid.ofRows
theorem box12112_11_gram60_run0_eq : (box12112_11_gram59_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_11_gram60_run0 := by decide +kernel

theorem box12112_11_gram60_run : box12112_11_gram59_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_11_gram60_run0 :=
  box12112_11_gram60_run0_eq

def box12112_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram60_run0 0 0 2 3 (77640292251352) false).map Grid.toRows)
def box12112_11_gram60_left : Option (Grid 12) := box12112_11_gram60_leftRows.map Grid.ofRows
theorem box12112_11_gram60_left_eq : splitChild? row12112Orientation.signs box12112_11_gram60_run0 0 0 2 3 (77640292251352) false = box12112_11_gram60_left := by decide +kernel

def box12112_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram60_run0 0 0 2 3 (77640292251352) true).map Grid.toRows)
def box12112_11_gram60_right : Option (Grid 12) := box12112_11_gram60_rightRows.map Grid.ofRows
theorem box12112_11_gram60_right_eq : splitChild? row12112Orientation.signs box12112_11_gram60_run0 0 0 2 3 (77640292251352) true = box12112_11_gram60_right := by decide +kernel

def box12112_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram60_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_11_gram61_run0 : Option (Grid 12) := box12112_11_gram61_run0Rows.map Grid.ofRows
theorem box12112_11_gram61_run0_eq : (box12112_11_gram60_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_11_gram61_run0 := by decide +kernel

theorem box12112_11_gram61_run : box12112_11_gram60_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_11_gram61_run0 :=
  box12112_11_gram61_run0_eq

def box12112_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram61_run0 0 0 3 6 (-34151653309353) false).map Grid.toRows)
def box12112_11_gram61_left : Option (Grid 12) := box12112_11_gram61_leftRows.map Grid.ofRows
theorem box12112_11_gram61_left_eq : splitChild? row12112Orientation.signs box12112_11_gram61_run0 0 0 3 6 (-34151653309353) false = box12112_11_gram61_left := by decide +kernel

def box12112_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram61_run0 0 0 3 6 (-34151653309353) true).map Grid.toRows)
def box12112_11_gram61_right : Option (Grid 12) := box12112_11_gram61_rightRows.map Grid.ofRows
theorem box12112_11_gram61_right_eq : splitChild? row12112Orientation.signs box12112_11_gram61_run0 0 0 3 6 (-34151653309353) true = box12112_11_gram61_right := by decide +kernel

def box12112_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram61_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_11_gram123_run0 : Option (Grid 12) := box12112_11_gram123_run0Rows.map Grid.ofRows
theorem box12112_11_gram123_run0_eq : (box12112_11_gram61_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_11_gram123_run0 := by decide +kernel

theorem box12112_11_gram123_run : box12112_11_gram61_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_11_gram123_run0 :=
  box12112_11_gram123_run0_eq

def box12112_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_run0 0 0 2 8 (-159384271114962) false).map Grid.toRows)
def box12112_11_gram123_left : Option (Grid 12) := box12112_11_gram123_leftRows.map Grid.ofRows
theorem box12112_11_gram123_left_eq : splitChild? row12112Orientation.signs box12112_11_gram123_run0 0 0 2 8 (-159384271114962) false = box12112_11_gram123_left := by decide +kernel

def box12112_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_run0 0 0 2 8 (-159384271114962) true).map Grid.toRows)
def box12112_11_gram123_right : Option (Grid 12) := box12112_11_gram123_rightRows.map Grid.ofRows
theorem box12112_11_gram123_right_eq : splitChild? row12112Orientation.signs box12112_11_gram123_run0 0 0 2 8 (-159384271114962) true = box12112_11_gram123_right := by decide +kernel

theorem box12112_11_gram124_run : box12112_11_gram123_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram123_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram123_left

def box12112_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_left 0 0 2 3 (47795320204573) false).map Grid.toRows)
def box12112_11_gram124_left : Option (Grid 12) := box12112_11_gram124_leftRows.map Grid.ofRows
theorem box12112_11_gram124_left_eq : splitChild? row12112Orientation.signs box12112_11_gram123_left 0 0 2 3 (47795320204573) false = box12112_11_gram124_left := by decide +kernel

def box12112_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_left 0 0 2 3 (47795320204573) true).map Grid.toRows)
def box12112_11_gram124_right : Option (Grid 12) := box12112_11_gram124_rightRows.map Grid.ofRows
theorem box12112_11_gram124_right_eq : splitChild? row12112Orientation.signs box12112_11_gram123_left 0 0 2 3 (47795320204573) true = box12112_11_gram124_right := by decide +kernel

def box12112_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
def box12112_11_gram125_run0 : Option (Grid 12) := box12112_11_gram125_run0Rows.map Grid.ofRows
theorem box12112_11_gram125_run0_eq : (box12112_11_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_11_gram125_run0 := by decide +kernel

theorem box12112_11_gram125_run : box12112_11_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_11_gram125_run0 :=
  box12112_11_gram125_run0_eq

def box12112_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram125_run0 0 0 3 6 (-10136038120407) false).map Grid.toRows)
def box12112_11_gram125_left : Option (Grid 12) := box12112_11_gram125_leftRows.map Grid.ofRows
theorem box12112_11_gram125_left_eq : splitChild? row12112Orientation.signs box12112_11_gram125_run0 0 0 3 6 (-10136038120407) false = box12112_11_gram125_left := by decide +kernel

def box12112_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram125_run0 0 0 3 6 (-10136038120407) true).map Grid.toRows)
def box12112_11_gram125_right : Option (Grid 12) := box12112_11_gram125_rightRows.map Grid.ofRows
theorem box12112_11_gram125_right_eq : splitChild? row12112Orientation.signs box12112_11_gram125_run0 0 0 3 6 (-10136038120407) true = box12112_11_gram125_right := by decide +kernel

theorem box12112_11_gram155_run : box12112_11_gram123_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram123_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram123_right

def box12112_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_right 0 0 2 3 (48581940485434) false).map Grid.toRows)
def box12112_11_gram155_left : Option (Grid 12) := box12112_11_gram155_leftRows.map Grid.ofRows
theorem box12112_11_gram155_left_eq : splitChild? row12112Orientation.signs box12112_11_gram123_right 0 0 2 3 (48581940485434) false = box12112_11_gram155_left := by decide +kernel

def box12112_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram123_right 0 0 2 3 (48581940485434) true).map Grid.toRows)
def box12112_11_gram155_right : Option (Grid 12) := box12112_11_gram155_rightRows.map Grid.ofRows
theorem box12112_11_gram155_right_eq : splitChild? row12112Orientation.signs box12112_11_gram123_right 0 0 2 3 (48581940485434) true = box12112_11_gram155_right := by decide +kernel

theorem box12112_11_gram227_run : box12112_11_gram59_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram59_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram59_right

def box12112_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram59_right 0 0 2 3 (85078935475545) false).map Grid.toRows)
def box12112_11_gram227_left : Option (Grid 12) := box12112_11_gram227_leftRows.map Grid.ofRows
theorem box12112_11_gram227_left_eq : splitChild? row12112Orientation.signs box12112_11_gram59_right 0 0 2 3 (85078935475545) false = box12112_11_gram227_left := by decide +kernel

def box12112_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram59_right 0 0 2 3 (85078935475545) true).map Grid.toRows)
def box12112_11_gram227_right : Option (Grid 12) := box12112_11_gram227_rightRows.map Grid.ofRows
theorem box12112_11_gram227_right_eq : splitChild? row12112Orientation.signs box12112_11_gram59_right 0 0 2 3 (85078935475545) true = box12112_11_gram227_right := by decide +kernel

def box12112_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram227_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_11_gram228_run0 : Option (Grid 12) := box12112_11_gram228_run0Rows.map Grid.ofRows
theorem box12112_11_gram228_run0_eq : (box12112_11_gram227_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_11_gram228_run0 := by decide +kernel

theorem box12112_11_gram228_run : box12112_11_gram227_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_11_gram228_run0 :=
  box12112_11_gram228_run0_eq

def box12112_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram228_run0 0 0 3 6 (-34151653309353) false).map Grid.toRows)
def box12112_11_gram228_left : Option (Grid 12) := box12112_11_gram228_leftRows.map Grid.ofRows
theorem box12112_11_gram228_left_eq : splitChild? row12112Orientation.signs box12112_11_gram228_run0 0 0 3 6 (-34151653309353) false = box12112_11_gram228_left := by decide +kernel

def box12112_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram228_run0 0 0 3 6 (-34151653309353) true).map Grid.toRows)
def box12112_11_gram228_right : Option (Grid 12) := box12112_11_gram228_rightRows.map Grid.ofRows
theorem box12112_11_gram228_right_eq : splitChild? row12112Orientation.signs box12112_11_gram228_run0 0 0 3 6 (-34151653309353) true = box12112_11_gram228_right := by decide +kernel

theorem box12112_11_gram352_run : box12112_11_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram0_right

def box12112_11_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_right 0 0 3 6 (109942037824325) false).map Grid.toRows)
def box12112_11_gram352_left : Option (Grid 12) := box12112_11_gram352_leftRows.map Grid.ofRows
theorem box12112_11_gram352_left_eq : splitChild? row12112Orientation.signs box12112_11_gram0_right 0 0 3 6 (109942037824325) false = box12112_11_gram352_left := by decide +kernel

def box12112_11_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram0_right 0 0 3 6 (109942037824325) true).map Grid.toRows)
def box12112_11_gram352_right : Option (Grid 12) := box12112_11_gram352_rightRows.map Grid.ofRows
theorem box12112_11_gram352_right_eq : splitChild? row12112Orientation.signs box12112_11_gram0_right 0 0 3 6 (109942037824325) true = box12112_11_gram352_right := by decide +kernel

theorem box12112_11_gram353_run : box12112_11_gram352_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram352_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram352_left

def box12112_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram352_left 0 0 2 8 (-112764043649813) false).map Grid.toRows)
def box12112_11_gram353_left : Option (Grid 12) := box12112_11_gram353_leftRows.map Grid.ofRows
theorem box12112_11_gram353_left_eq : splitChild? row12112Orientation.signs box12112_11_gram352_left 0 0 2 8 (-112764043649813) false = box12112_11_gram353_left := by decide +kernel

def box12112_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram352_left 0 0 2 8 (-112764043649813) true).map Grid.toRows)
def box12112_11_gram353_right : Option (Grid 12) := box12112_11_gram353_rightRows.map Grid.ofRows
theorem box12112_11_gram353_right_eq : splitChild? row12112Orientation.signs box12112_11_gram352_left 0 0 2 8 (-112764043649813) true = box12112_11_gram353_right := by decide +kernel

def box12112_11_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram353_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_11_gram354_run0 : Option (Grid 12) := box12112_11_gram354_run0Rows.map Grid.ofRows
theorem box12112_11_gram354_run0_eq : (box12112_11_gram353_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_11_gram354_run0 := by decide +kernel

theorem box12112_11_gram354_run : box12112_11_gram353_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_11_gram354_run0 :=
  box12112_11_gram354_run0_eq

def box12112_11_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram354_run0 0 0 2 3 (77640292251352) false).map Grid.toRows)
def box12112_11_gram354_left : Option (Grid 12) := box12112_11_gram354_leftRows.map Grid.ofRows
theorem box12112_11_gram354_left_eq : splitChild? row12112Orientation.signs box12112_11_gram354_run0 0 0 2 3 (77640292251352) false = box12112_11_gram354_left := by decide +kernel

def box12112_11_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram354_run0 0 0 2 3 (77640292251352) true).map Grid.toRows)
def box12112_11_gram354_right : Option (Grid 12) := box12112_11_gram354_rightRows.map Grid.ofRows
theorem box12112_11_gram354_right_eq : splitChild? row12112Orientation.signs box12112_11_gram354_run0 0 0 2 3 (77640292251352) true = box12112_11_gram354_right := by decide +kernel

theorem box12112_11_gram355_run : box12112_11_gram354_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram354_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram354_left

def box12112_11_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram354_left 0 0 3 6 (61910807446432) false).map Grid.toRows)
def box12112_11_gram355_left : Option (Grid 12) := box12112_11_gram355_leftRows.map Grid.ofRows
theorem box12112_11_gram355_left_eq : splitChild? row12112Orientation.signs box12112_11_gram354_left 0 0 3 6 (61910807446432) false = box12112_11_gram355_left := by decide +kernel

def box12112_11_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram354_left 0 0 3 6 (61910807446432) true).map Grid.toRows)
def box12112_11_gram355_right : Option (Grid 12) := box12112_11_gram355_rightRows.map Grid.ofRows
theorem box12112_11_gram355_right_eq : splitChild? row12112Orientation.signs box12112_11_gram354_left 0 0 3 6 (61910807446432) true = box12112_11_gram355_right := by decide +kernel

def box12112_11_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram355_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_11_gram356_run0 : Option (Grid 12) := box12112_11_gram356_run0Rows.map Grid.ofRows
theorem box12112_11_gram356_run0_eq : (box12112_11_gram355_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_11_gram356_run0 := by decide +kernel

theorem box12112_11_gram356_run : box12112_11_gram355_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_11_gram356_run0 :=
  box12112_11_gram356_run0_eq

def box12112_11_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram356_run0 0 0 2 8 (-159384271114962) false).map Grid.toRows)
def box12112_11_gram356_left : Option (Grid 12) := box12112_11_gram356_leftRows.map Grid.ofRows
theorem box12112_11_gram356_left_eq : splitChild? row12112Orientation.signs box12112_11_gram356_run0 0 0 2 8 (-159384271114962) false = box12112_11_gram356_left := by decide +kernel

def box12112_11_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram356_run0 0 0 2 8 (-159384271114962) true).map Grid.toRows)
def box12112_11_gram356_right : Option (Grid 12) := box12112_11_gram356_rightRows.map Grid.ofRows
theorem box12112_11_gram356_right_eq : splitChild? row12112Orientation.signs box12112_11_gram356_run0 0 0 2 8 (-159384271114962) true = box12112_11_gram356_right := by decide +kernel

theorem box12112_11_gram380_run : box12112_11_gram356_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram356_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram356_right

def box12112_11_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram356_right 0 0 2 3 (48581940485434) false).map Grid.toRows)
def box12112_11_gram380_left : Option (Grid 12) := box12112_11_gram380_leftRows.map Grid.ofRows
theorem box12112_11_gram380_left_eq : splitChild? row12112Orientation.signs box12112_11_gram356_right 0 0 2 3 (48581940485434) false = box12112_11_gram380_left := by decide +kernel

def box12112_11_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram356_right 0 0 2 3 (48581940485434) true).map Grid.toRows)
def box12112_11_gram380_right : Option (Grid 12) := box12112_11_gram380_rightRows.map Grid.ofRows
theorem box12112_11_gram380_right_eq : splitChild? row12112Orientation.signs box12112_11_gram356_right 0 0 2 3 (48581940485434) true = box12112_11_gram380_right := by decide +kernel

theorem box12112_11_gram501_run : box12112_11_gram353_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram353_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram353_right

def box12112_11_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram353_right 0 0 2 3 (85246305202613) false).map Grid.toRows)
def box12112_11_gram501_left : Option (Grid 12) := box12112_11_gram501_leftRows.map Grid.ofRows
theorem box12112_11_gram501_left_eq : splitChild? row12112Orientation.signs box12112_11_gram353_right 0 0 2 3 (85246305202613) false = box12112_11_gram501_left := by decide +kernel

def box12112_11_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram353_right 0 0 2 3 (85246305202613) true).map Grid.toRows)
def box12112_11_gram501_right : Option (Grid 12) := box12112_11_gram501_rightRows.map Grid.ofRows
theorem box12112_11_gram501_right_eq : splitChild? row12112Orientation.signs box12112_11_gram353_right 0 0 2 3 (85246305202613) true = box12112_11_gram501_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
