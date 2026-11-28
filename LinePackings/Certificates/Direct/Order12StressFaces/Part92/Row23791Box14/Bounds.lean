module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23791_14_start : Option (Grid 12) := box23791_14_startRows.map Grid.ofRows
theorem box23791_14_start_eq : (some (angleStart row23791Pattern row23791Cuts (208959985835573, 209329421742506))) = box23791_14_start := by decide +kernel

def box23791_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_start.bind (run row23791Orientation.signs 3 0x216573822160))).map Grid.toRows)
def box23791_14_gram0_run0 : Option (Grid 12) := box23791_14_gram0_run0Rows.map Grid.ofRows
theorem box23791_14_gram0_run0_eq : (box23791_14_start.bind (run row23791Orientation.signs 3 0x216573822160)) = box23791_14_gram0_run0 := by decide +kernel

theorem box23791_14_gram0_run : box23791_14_start.bind (run row23791Orientation.signs 3 0x216573822160) = box23791_14_gram0_run0 :=
  box23791_14_gram0_run0_eq

def box23791_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram0_run0 0 0 0 7 (126924924247892) false).map Grid.toRows)
def box23791_14_gram0_left : Option (Grid 12) := box23791_14_gram0_leftRows.map Grid.ofRows
theorem box23791_14_gram0_left_eq : splitChild? row23791Orientation.signs box23791_14_gram0_run0 0 0 0 7 (126924924247892) false = box23791_14_gram0_left := by decide +kernel

def box23791_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram0_run0 0 0 0 7 (126924924247892) true).map Grid.toRows)
def box23791_14_gram0_right : Option (Grid 12) := box23791_14_gram0_rightRows.map Grid.ofRows
theorem box23791_14_gram0_right_eq : splitChild? row23791Orientation.signs box23791_14_gram0_run0 0 0 0 7 (126924924247892) true = box23791_14_gram0_right := by decide +kernel

def box23791_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram0_left.bind (run row23791Orientation.signs 11 0x70828061213032106152213032102130321021303210))).map Grid.toRows)
def box23791_14_gram1_run0 : Option (Grid 12) := box23791_14_gram1_run0Rows.map Grid.ofRows
theorem box23791_14_gram1_run0_eq : (box23791_14_gram0_left.bind (run row23791Orientation.signs 11 0x70828061213032106152213032102130321021303210)) = box23791_14_gram1_run0 := by decide +kernel

theorem box23791_14_gram1_run : box23791_14_gram0_left.bind (run row23791Orientation.signs 11 0x70828061213032106152213032102130321021303210) = box23791_14_gram1_run0 :=
  box23791_14_gram1_run0_eq

def box23791_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram1_run0 0 0 0 7 (85722737773445) false).map Grid.toRows)
def box23791_14_gram1_left : Option (Grid 12) := box23791_14_gram1_leftRows.map Grid.ofRows
theorem box23791_14_gram1_left_eq : splitChild? row23791Orientation.signs box23791_14_gram1_run0 0 0 0 7 (85722737773445) false = box23791_14_gram1_left := by decide +kernel

def box23791_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram1_run0 0 0 0 7 (85722737773445) true).map Grid.toRows)
def box23791_14_gram1_right : Option (Grid 12) := box23791_14_gram1_rightRows.map Grid.ofRows
theorem box23791_14_gram1_right_eq : splitChild? row23791Orientation.signs box23791_14_gram1_run0 0 0 0 7 (85722737773445) true = box23791_14_gram1_right := by decide +kernel

theorem box23791_14_gram5_run : box23791_14_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram1_right

def box23791_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram1_right 0 0 1 2 (88609562211888) false).map Grid.toRows)
def box23791_14_gram5_left : Option (Grid 12) := box23791_14_gram5_leftRows.map Grid.ofRows
theorem box23791_14_gram5_left_eq : splitChild? row23791Orientation.signs box23791_14_gram1_right 0 0 1 2 (88609562211888) false = box23791_14_gram5_left := by decide +kernel

def box23791_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram1_right 0 0 1 2 (88609562211888) true).map Grid.toRows)
def box23791_14_gram5_right : Option (Grid 12) := box23791_14_gram5_rightRows.map Grid.ofRows
theorem box23791_14_gram5_right_eq : splitChild? row23791Orientation.signs box23791_14_gram1_right 0 0 1 2 (88609562211888) true = box23791_14_gram5_right := by decide +kernel

theorem box23791_14_gram40_run : box23791_14_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram0_right

def box23791_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram0_right 0 0 0 7 (168127172995199) false).map Grid.toRows)
def box23791_14_gram40_left : Option (Grid 12) := box23791_14_gram40_leftRows.map Grid.ofRows
theorem box23791_14_gram40_left_eq : splitChild? row23791Orientation.signs box23791_14_gram0_right 0 0 0 7 (168127172995199) false = box23791_14_gram40_left := by decide +kernel

def box23791_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram0_right 0 0 0 7 (168127172995199) true).map Grid.toRows)
def box23791_14_gram40_right : Option (Grid 12) := box23791_14_gram40_rightRows.map Grid.ofRows
theorem box23791_14_gram40_right_eq : splitChild? row23791Orientation.signs box23791_14_gram0_right 0 0 0 7 (168127172995199) true = box23791_14_gram40_right := by decide +kernel

theorem box23791_14_gram41_run : box23791_14_gram40_left.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram40_left :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram40_left

def box23791_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram40_left 0 0 1 2 (88609562211888) false).map Grid.toRows)
def box23791_14_gram41_left : Option (Grid 12) := box23791_14_gram41_leftRows.map Grid.ofRows
theorem box23791_14_gram41_left_eq : splitChild? row23791Orientation.signs box23791_14_gram40_left 0 0 1 2 (88609562211888) false = box23791_14_gram41_left := by decide +kernel

def box23791_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram40_left 0 0 1 2 (88609562211888) true).map Grid.toRows)
def box23791_14_gram41_right : Option (Grid 12) := box23791_14_gram41_rightRows.map Grid.ofRows
theorem box23791_14_gram41_right_eq : splitChild? row23791Orientation.signs box23791_14_gram40_left 0 0 1 2 (88609562211888) true = box23791_14_gram41_right := by decide +kernel

theorem box23791_14_gram64_run : box23791_14_gram40_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram40_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram40_right

def box23791_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram40_right 0 0 1 2 (88609562211888) false).map Grid.toRows)
def box23791_14_gram64_left : Option (Grid 12) := box23791_14_gram64_leftRows.map Grid.ofRows
theorem box23791_14_gram64_left_eq : splitChild? row23791Orientation.signs box23791_14_gram40_right 0 0 1 2 (88609562211888) false = box23791_14_gram64_left := by decide +kernel

def box23791_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram40_right 0 0 1 2 (88609562211888) true).map Grid.toRows)
def box23791_14_gram64_right : Option (Grid 12) := box23791_14_gram64_rightRows.map Grid.ofRows
theorem box23791_14_gram64_right_eq : splitChild? row23791Orientation.signs box23791_14_gram40_right 0 0 1 2 (88609562211888) true = box23791_14_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
