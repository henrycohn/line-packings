module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box27658_1_start : Option (Grid 12) := box27658_1_startRows.map Grid.ofRows
theorem box27658_1_start_eq : (some (angleStart row27658Pattern row27658Cuts (204157319045446, 204526754952379))) = box27658_1_start := by decide +kernel

def box27658_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_start.bind (run row27658Orientation.signs 4 0x3210b18495636152))).map Grid.toRows)
def box27658_1_gram0_run0 : Option (Grid 12) := box27658_1_gram0_run0Rows.map Grid.ofRows
theorem box27658_1_gram0_run0_eq : (box27658_1_start.bind (run row27658Orientation.signs 4 0x3210b18495636152)) = box27658_1_gram0_run0 := by decide +kernel

theorem box27658_1_gram0_run : box27658_1_start.bind (run row27658Orientation.signs 4 0x3210b18495636152) = box27658_1_gram0_run0 :=
  box27658_1_gram0_run0_eq

def box27658_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
def box27658_1_gram0_left : Option (Grid 12) := box27658_1_gram0_leftRows.map Grid.ofRows
theorem box27658_1_gram0_left_eq : splitChild? row27658Orientation.signs box27658_1_gram0_run0 0 0 0 7 (109603744591009) false = box27658_1_gram0_left := by decide +kernel

def box27658_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
def box27658_1_gram0_right : Option (Grid 12) := box27658_1_gram0_rightRows.map Grid.ofRows
theorem box27658_1_gram0_right_eq : splitChild? row27658Orientation.signs box27658_1_gram0_run0 0 0 0 7 (109603744591009) true = box27658_1_gram0_right := by decide +kernel

theorem box27658_1_gram1_run : box27658_1_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram0_left

def box27658_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_left 0 0 1 7 (-104140002608186) false).map Grid.toRows)
def box27658_1_gram1_left : Option (Grid 12) := box27658_1_gram1_leftRows.map Grid.ofRows
theorem box27658_1_gram1_left_eq : splitChild? row27658Orientation.signs box27658_1_gram0_left 0 0 1 7 (-104140002608186) false = box27658_1_gram1_left := by decide +kernel

def box27658_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_left 0 0 1 7 (-104140002608186) true).map Grid.toRows)
def box27658_1_gram1_right : Option (Grid 12) := box27658_1_gram1_rightRows.map Grid.ofRows
theorem box27658_1_gram1_right_eq : splitChild? row27658Orientation.signs box27658_1_gram0_left 0 0 1 7 (-104140002608186) true = box27658_1_gram1_right := by decide +kernel

def box27658_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram1_left.bind (run row27658Orientation.signs 1 0x8271))).map Grid.toRows)
def box27658_1_gram2_run0 : Option (Grid 12) := box27658_1_gram2_run0Rows.map Grid.ofRows
theorem box27658_1_gram2_run0_eq : (box27658_1_gram1_left.bind (run row27658Orientation.signs 1 0x8271)) = box27658_1_gram2_run0 := by decide +kernel

theorem box27658_1_gram2_run : box27658_1_gram1_left.bind (run row27658Orientation.signs 1 0x8271) = box27658_1_gram2_run0 :=
  box27658_1_gram2_run0_eq

def box27658_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram2_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
def box27658_1_gram2_left : Option (Grid 12) := box27658_1_gram2_leftRows.map Grid.ofRows
theorem box27658_1_gram2_left_eq : splitChild? row27658Orientation.signs box27658_1_gram2_run0 0 0 0 7 (62142239410324) false = box27658_1_gram2_left := by decide +kernel

def box27658_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram2_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
def box27658_1_gram2_right : Option (Grid 12) := box27658_1_gram2_rightRows.map Grid.ofRows
theorem box27658_1_gram2_right_eq : splitChild? row27658Orientation.signs box27658_1_gram2_run0 0 0 0 7 (62142239410324) true = box27658_1_gram2_right := by decide +kernel

theorem box27658_1_gram45_run : box27658_1_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram1_right

def box27658_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram1_right 0 0 0 7 (62142239410324) false).map Grid.toRows)
def box27658_1_gram45_left : Option (Grid 12) := box27658_1_gram45_leftRows.map Grid.ofRows
theorem box27658_1_gram45_left_eq : splitChild? row27658Orientation.signs box27658_1_gram1_right 0 0 0 7 (62142239410324) false = box27658_1_gram45_left := by decide +kernel

def box27658_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram1_right 0 0 0 7 (62142239410324) true).map Grid.toRows)
def box27658_1_gram45_right : Option (Grid 12) := box27658_1_gram45_rightRows.map Grid.ofRows
theorem box27658_1_gram45_right_eq : splitChild? row27658Orientation.signs box27658_1_gram1_right 0 0 0 7 (62142239410324) true = box27658_1_gram45_right := by decide +kernel

theorem box27658_1_gram47_run : box27658_1_gram45_right.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram45_right :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram45_right

def box27658_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram45_right 0 0 1 7 (-59410368418913) false).map Grid.toRows)
def box27658_1_gram47_left : Option (Grid 12) := box27658_1_gram47_leftRows.map Grid.ofRows
theorem box27658_1_gram47_left_eq : splitChild? row27658Orientation.signs box27658_1_gram45_right 0 0 1 7 (-59410368418913) false = box27658_1_gram47_left := by decide +kernel

def box27658_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram45_right 0 0 1 7 (-59410368418913) true).map Grid.toRows)
def box27658_1_gram47_right : Option (Grid 12) := box27658_1_gram47_rightRows.map Grid.ofRows
theorem box27658_1_gram47_right_eq : splitChild? row27658Orientation.signs box27658_1_gram45_right 0 0 1 7 (-59410368418913) true = box27658_1_gram47_right := by decide +kernel

def box27658_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram47_left.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_1_gram48_run0 : Option (Grid 12) := box27658_1_gram48_run0Rows.map Grid.ofRows
theorem box27658_1_gram48_run0_eq : (box27658_1_gram47_left.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_1_gram48_run0 := by decide +kernel

theorem box27658_1_gram48_run : box27658_1_gram47_left.bind (run row27658Orientation.signs 2 0x85415471) = box27658_1_gram48_run0 :=
  box27658_1_gram48_run0_eq

def box27658_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram48_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
def box27658_1_gram48_left : Option (Grid 12) := box27658_1_gram48_leftRows.map Grid.ofRows
theorem box27658_1_gram48_left_eq : splitChild? row27658Orientation.signs box27658_1_gram48_run0 0 0 0 7 (85872992000666) false = box27658_1_gram48_left := by decide +kernel

def box27658_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram48_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
def box27658_1_gram48_right : Option (Grid 12) := box27658_1_gram48_rightRows.map Grid.ofRows
theorem box27658_1_gram48_right_eq : splitChild? row27658Orientation.signs box27658_1_gram48_run0 0 0 0 7 (85872992000666) true = box27658_1_gram48_right := by decide +kernel

theorem box27658_1_gram78_run : box27658_1_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram0_right

def box27658_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_right 0 0 1 7 (-77507760610256) false).map Grid.toRows)
def box27658_1_gram78_left : Option (Grid 12) := box27658_1_gram78_leftRows.map Grid.ofRows
theorem box27658_1_gram78_left_eq : splitChild? row27658Orientation.signs box27658_1_gram0_right 0 0 1 7 (-77507760610256) false = box27658_1_gram78_left := by decide +kernel

def box27658_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram0_right 0 0 1 7 (-77507760610256) true).map Grid.toRows)
def box27658_1_gram78_right : Option (Grid 12) := box27658_1_gram78_rightRows.map Grid.ofRows
theorem box27658_1_gram78_right_eq : splitChild? row27658Orientation.signs box27658_1_gram0_right 0 0 1 7 (-77507760610256) true = box27658_1_gram78_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
