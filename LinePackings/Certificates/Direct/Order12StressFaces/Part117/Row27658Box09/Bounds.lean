module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27658_9_start : Option (Grid 12) := box27658_9_startRows.map Grid.ofRows
theorem box27658_9_start_eq : (some (angleStart row27658Pattern row27658Cuts (207112806300908, 207482242207841))) = box27658_9_start := by decide +kernel

def box27658_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_start.bind (run row27658Orientation.signs 3 0xb184a1526152))).map Grid.toRows)
def box27658_9_gram0_run0 : Option (Grid 12) := box27658_9_gram0_run0Rows.map Grid.ofRows
theorem box27658_9_gram0_run0_eq : (box27658_9_start.bind (run row27658Orientation.signs 3 0xb184a1526152)) = box27658_9_gram0_run0 := by decide +kernel

theorem box27658_9_gram0_run : box27658_9_start.bind (run row27658Orientation.signs 3 0xb184a1526152) = box27658_9_gram0_run0 :=
  box27658_9_gram0_run0_eq

def box27658_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram0_run0 0 0 1 7 (-114872357371954) false).map Grid.toRows)
def box27658_9_gram0_left : Option (Grid 12) := box27658_9_gram0_leftRows.map Grid.ofRows
theorem box27658_9_gram0_left_eq : splitChild? row27658Orientation.signs box27658_9_gram0_run0 0 0 1 7 (-114872357371954) false = box27658_9_gram0_left := by decide +kernel

def box27658_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram0_run0 0 0 1 7 (-114872357371954) true).map Grid.toRows)
def box27658_9_gram0_right : Option (Grid 12) := box27658_9_gram0_rightRows.map Grid.ofRows
theorem box27658_9_gram0_right_eq : splitChild? row27658Orientation.signs box27658_9_gram0_run0 0 0 1 7 (-114872357371954) true = box27658_9_gram0_right := by decide +kernel

def box27658_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram0_left.bind (run row27658Orientation.signs 4 0x3210a17591748271))).map Grid.toRows)
def box27658_9_gram1_run0 : Option (Grid 12) := box27658_9_gram1_run0Rows.map Grid.ofRows
theorem box27658_9_gram1_run0_eq : (box27658_9_gram0_left.bind (run row27658Orientation.signs 4 0x3210a17591748271)) = box27658_9_gram1_run0 := by decide +kernel

theorem box27658_9_gram1_run : box27658_9_gram0_left.bind (run row27658Orientation.signs 4 0x3210a17591748271) = box27658_9_gram1_run0 :=
  box27658_9_gram1_run0_eq

def box27658_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram1_run0 0 0 0 7 (81572549180307) false).map Grid.toRows)
def box27658_9_gram1_left : Option (Grid 12) := box27658_9_gram1_leftRows.map Grid.ofRows
theorem box27658_9_gram1_left_eq : splitChild? row27658Orientation.signs box27658_9_gram1_run0 0 0 0 7 (81572549180307) false = box27658_9_gram1_left := by decide +kernel

def box27658_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram1_run0 0 0 0 7 (81572549180307) true).map Grid.toRows)
def box27658_9_gram1_right : Option (Grid 12) := box27658_9_gram1_rightRows.map Grid.ofRows
theorem box27658_9_gram1_right_eq : splitChild? row27658Orientation.signs box27658_9_gram1_run0 0 0 0 7 (81572549180307) true = box27658_9_gram1_right := by decide +kernel

theorem box27658_9_gram2_run : box27658_9_gram1_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram1_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram1_left

def box27658_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram1_left 0 0 0 7 (52444978021110) false).map Grid.toRows)
def box27658_9_gram2_left : Option (Grid 12) := box27658_9_gram2_leftRows.map Grid.ofRows
theorem box27658_9_gram2_left_eq : splitChild? row27658Orientation.signs box27658_9_gram1_left 0 0 0 7 (52444978021110) false = box27658_9_gram2_left := by decide +kernel

def box27658_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram1_left 0 0 0 7 (52444978021110) true).map Grid.toRows)
def box27658_9_gram2_right : Option (Grid 12) := box27658_9_gram2_rightRows.map Grid.ofRows
theorem box27658_9_gram2_right_eq : splitChild? row27658Orientation.signs box27658_9_gram1_left 0 0 0 7 (52444978021110) true = box27658_9_gram2_right := by decide +kernel

def box27658_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram2_right.bind (run row27658Orientation.signs 1 0x5021))).map Grid.toRows)
def box27658_9_gram10_run0 : Option (Grid 12) := box27658_9_gram10_run0Rows.map Grid.ofRows
theorem box27658_9_gram10_run0_eq : (box27658_9_gram2_right.bind (run row27658Orientation.signs 1 0x5021)) = box27658_9_gram10_run0 := by decide +kernel

theorem box27658_9_gram10_run : box27658_9_gram2_right.bind (run row27658Orientation.signs 1 0x5021) = box27658_9_gram10_run0 :=
  box27658_9_gram10_run0_eq

def box27658_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram10_run0 0 0 1 7 (-131380323393543) false).map Grid.toRows)
def box27658_9_gram10_left : Option (Grid 12) := box27658_9_gram10_leftRows.map Grid.ofRows
theorem box27658_9_gram10_left_eq : splitChild? row27658Orientation.signs box27658_9_gram10_run0 0 0 1 7 (-131380323393543) false = box27658_9_gram10_left := by decide +kernel

def box27658_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram10_run0 0 0 1 7 (-131380323393543) true).map Grid.toRows)
def box27658_9_gram10_right : Option (Grid 12) := box27658_9_gram10_rightRows.map Grid.ofRows
theorem box27658_9_gram10_right_eq : splitChild? row27658Orientation.signs box27658_9_gram10_run0 0 0 1 7 (-131380323393543) true = box27658_9_gram10_right := by decide +kernel

def box27658_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471))).map Grid.toRows)
def box27658_9_gram16_run0 : Option (Grid 12) := box27658_9_gram16_run0Rows.map Grid.ofRows
theorem box27658_9_gram16_run0_eq : (box27658_9_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471)) = box27658_9_gram16_run0 := by decide +kernel

theorem box27658_9_gram16_run : box27658_9_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471) = box27658_9_gram16_run0 :=
  box27658_9_gram16_run0_eq

def box27658_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram16_run0 0 0 0 7 (67008763600708) false).map Grid.toRows)
def box27658_9_gram16_left : Option (Grid 12) := box27658_9_gram16_leftRows.map Grid.ofRows
theorem box27658_9_gram16_left_eq : splitChild? row27658Orientation.signs box27658_9_gram16_run0 0 0 0 7 (67008763600708) false = box27658_9_gram16_left := by decide +kernel

def box27658_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram16_run0 0 0 0 7 (67008763600708) true).map Grid.toRows)
def box27658_9_gram16_right : Option (Grid 12) := box27658_9_gram16_rightRows.map Grid.ofRows
theorem box27658_9_gram16_right_eq : splitChild? row27658Orientation.signs box27658_9_gram16_run0 0 0 0 7 (67008763600708) true = box27658_9_gram16_right := by decide +kernel

theorem box27658_9_gram44_run : box27658_9_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram0_right

def box27658_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram0_right 0 0 0 7 (113417175218204) false).map Grid.toRows)
def box27658_9_gram44_left : Option (Grid 12) := box27658_9_gram44_leftRows.map Grid.ofRows
theorem box27658_9_gram44_left_eq : splitChild? row27658Orientation.signs box27658_9_gram0_right 0 0 0 7 (113417175218204) false = box27658_9_gram44_left := by decide +kernel

def box27658_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram0_right 0 0 0 7 (113417175218204) true).map Grid.toRows)
def box27658_9_gram44_right : Option (Grid 12) := box27658_9_gram44_rightRows.map Grid.ofRows
theorem box27658_9_gram44_right_eq : splitChild? row27658Orientation.signs box27658_9_gram0_right 0 0 0 7 (113417175218204) true = box27658_9_gram44_right := by decide +kernel

theorem box27658_9_gram45_run : box27658_9_gram44_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram44_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram44_left

def box27658_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram44_left 0 0 1 7 (-69094882116934) false).map Grid.toRows)
def box27658_9_gram45_left : Option (Grid 12) := box27658_9_gram45_leftRows.map Grid.ofRows
theorem box27658_9_gram45_left_eq : splitChild? row27658Orientation.signs box27658_9_gram44_left 0 0 1 7 (-69094882116934) false = box27658_9_gram45_left := by decide +kernel

def box27658_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram44_left 0 0 1 7 (-69094882116934) true).map Grid.toRows)
def box27658_9_gram45_right : Option (Grid 12) := box27658_9_gram45_rightRows.map Grid.ofRows
theorem box27658_9_gram45_right_eq : splitChild? row27658Orientation.signs box27658_9_gram44_left 0 0 1 7 (-69094882116934) true = box27658_9_gram45_right := by decide +kernel

theorem box27658_9_gram46_run : box27658_9_gram45_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram45_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram45_left

def box27658_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram45_left 0 0 0 7 (68367291040059) false).map Grid.toRows)
def box27658_9_gram46_left : Option (Grid 12) := box27658_9_gram46_leftRows.map Grid.ofRows
theorem box27658_9_gram46_left_eq : splitChild? row27658Orientation.signs box27658_9_gram45_left 0 0 0 7 (68367291040059) false = box27658_9_gram46_left := by decide +kernel

def box27658_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram45_left 0 0 0 7 (68367291040059) true).map Grid.toRows)
def box27658_9_gram46_right : Option (Grid 12) := box27658_9_gram46_rightRows.map Grid.ofRows
theorem box27658_9_gram46_right_eq : splitChild? row27658Orientation.signs box27658_9_gram45_left 0 0 0 7 (68367291040059) true = box27658_9_gram46_right := by decide +kernel

theorem box27658_9_gram56_run : box27658_9_gram46_right.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram46_right :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram46_right

def box27658_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram46_right 0 0 1 7 (-91983619744444) false).map Grid.toRows)
def box27658_9_gram56_left : Option (Grid 12) := box27658_9_gram56_leftRows.map Grid.ofRows
theorem box27658_9_gram56_left_eq : splitChild? row27658Orientation.signs box27658_9_gram46_right 0 0 1 7 (-91983619744444) false = box27658_9_gram56_left := by decide +kernel

def box27658_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram46_right 0 0 1 7 (-91983619744444) true).map Grid.toRows)
def box27658_9_gram56_right : Option (Grid 12) := box27658_9_gram56_rightRows.map Grid.ofRows
theorem box27658_9_gram56_right_eq : splitChild? row27658Orientation.signs box27658_9_gram46_right 0 0 1 7 (-91983619744444) true = box27658_9_gram56_right := by decide +kernel

def box27658_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram56_left.bind (run row27658Orientation.signs 2 0x82718071))).map Grid.toRows)
def box27658_9_gram57_run0 : Option (Grid 12) := box27658_9_gram57_run0Rows.map Grid.ofRows
theorem box27658_9_gram57_run0_eq : (box27658_9_gram56_left.bind (run row27658Orientation.signs 2 0x82718071)) = box27658_9_gram57_run0 := by decide +kernel

theorem box27658_9_gram57_run : box27658_9_gram56_left.bind (run row27658Orientation.signs 2 0x82718071) = box27658_9_gram57_run0 :=
  box27658_9_gram57_run0_eq

def box27658_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram57_run0 0 0 0 7 (90892233129131) false).map Grid.toRows)
def box27658_9_gram57_left : Option (Grid 12) := box27658_9_gram57_leftRows.map Grid.ofRows
theorem box27658_9_gram57_left_eq : splitChild? row27658Orientation.signs box27658_9_gram57_run0 0 0 0 7 (90892233129131) false = box27658_9_gram57_left := by decide +kernel

def box27658_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram57_run0 0 0 0 7 (90892233129131) true).map Grid.toRows)
def box27658_9_gram57_right : Option (Grid 12) := box27658_9_gram57_rightRows.map Grid.ofRows
theorem box27658_9_gram57_right_eq : splitChild? row27658Orientation.signs box27658_9_gram57_run0 0 0 0 7 (90892233129131) true = box27658_9_gram57_right := by decide +kernel

theorem box27658_9_gram58_run : box27658_9_gram57_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram57_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram57_left

def box27658_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram57_left 0 0 1 7 (-103427988558199) false).map Grid.toRows)
def box27658_9_gram58_left : Option (Grid 12) := box27658_9_gram58_leftRows.map Grid.ofRows
theorem box27658_9_gram58_left_eq : splitChild? row27658Orientation.signs box27658_9_gram57_left 0 0 1 7 (-103427988558199) false = box27658_9_gram58_left := by decide +kernel

def box27658_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram57_left 0 0 1 7 (-103427988558199) true).map Grid.toRows)
def box27658_9_gram58_right : Option (Grid 12) := box27658_9_gram58_rightRows.map Grid.ofRows
theorem box27658_9_gram58_right_eq : splitChild? row27658Orientation.signs box27658_9_gram57_left 0 0 1 7 (-103427988558199) true = box27658_9_gram58_right := by decide +kernel

def box27658_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram56_right.bind (run row27658Orientation.signs 3 0x854195745471))).map Grid.toRows)
def box27658_9_gram100_run0 : Option (Grid 12) := box27658_9_gram100_run0Rows.map Grid.ofRows
theorem box27658_9_gram100_run0_eq : (box27658_9_gram56_right.bind (run row27658Orientation.signs 3 0x854195745471)) = box27658_9_gram100_run0 := by decide +kernel

theorem box27658_9_gram100_run : box27658_9_gram56_right.bind (run row27658Orientation.signs 3 0x854195745471) = box27658_9_gram100_run0 :=
  box27658_9_gram100_run0_eq

def box27658_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram100_run0 0 0 0 7 (90892233129131) false).map Grid.toRows)
def box27658_9_gram100_left : Option (Grid 12) := box27658_9_gram100_leftRows.map Grid.ofRows
theorem box27658_9_gram100_left_eq : splitChild? row27658Orientation.signs box27658_9_gram100_run0 0 0 0 7 (90892233129131) false = box27658_9_gram100_left := by decide +kernel

def box27658_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram100_run0 0 0 0 7 (90892233129131) true).map Grid.toRows)
def box27658_9_gram100_right : Option (Grid 12) := box27658_9_gram100_rightRows.map Grid.ofRows
theorem box27658_9_gram100_right_eq : splitChild? row27658Orientation.signs box27658_9_gram100_run0 0 0 0 7 (90892233129131) true = box27658_9_gram100_right := by decide +kernel

theorem box27658_9_gram110_run : box27658_9_gram100_right.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram100_right :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram100_right

def box27658_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram100_right 0 0 1 7 (-80539250930689) false).map Grid.toRows)
def box27658_9_gram110_left : Option (Grid 12) := box27658_9_gram110_leftRows.map Grid.ofRows
theorem box27658_9_gram110_left_eq : splitChild? row27658Orientation.signs box27658_9_gram100_right 0 0 1 7 (-80539250930689) false = box27658_9_gram110_left := by decide +kernel

def box27658_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram100_right 0 0 1 7 (-80539250930689) true).map Grid.toRows)
def box27658_9_gram110_right : Option (Grid 12) := box27658_9_gram110_rightRows.map Grid.ofRows
theorem box27658_9_gram110_right_eq : splitChild? row27658Orientation.signs box27658_9_gram100_right 0 0 1 7 (-80539250930689) true = box27658_9_gram110_right := by decide +kernel

theorem box27658_9_gram140_run : box27658_9_gram44_right.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram44_right :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram44_right

def box27658_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram44_right 0 0 1 7 (-69094882116934) false).map Grid.toRows)
def box27658_9_gram140_left : Option (Grid 12) := box27658_9_gram140_leftRows.map Grid.ofRows
theorem box27658_9_gram140_left_eq : splitChild? row27658Orientation.signs box27658_9_gram44_right 0 0 1 7 (-69094882116934) false = box27658_9_gram140_left := by decide +kernel

def box27658_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram44_right 0 0 1 7 (-69094882116934) true).map Grid.toRows)
def box27658_9_gram140_right : Option (Grid 12) := box27658_9_gram140_rightRows.map Grid.ofRows
theorem box27658_9_gram140_right_eq : splitChild? row27658Orientation.signs box27658_9_gram44_right 0 0 1 7 (-69094882116934) true = box27658_9_gram140_right := by decide +kernel

def box27658_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram140_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_9_gram141_run0 : Option (Grid 12) := box27658_9_gram141_run0Rows.map Grid.ofRows
theorem box27658_9_gram141_run0_eq : (box27658_9_gram140_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_9_gram141_run0 := by decide +kernel

theorem box27658_9_gram141_run : box27658_9_gram140_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_9_gram141_run0 :=
  box27658_9_gram141_run0_eq

def box27658_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram141_run0 0 0 0 7 (158281679986807) false).map Grid.toRows)
def box27658_9_gram141_left : Option (Grid 12) := box27658_9_gram141_leftRows.map Grid.ofRows
theorem box27658_9_gram141_left_eq : splitChild? row27658Orientation.signs box27658_9_gram141_run0 0 0 0 7 (158281679986807) false = box27658_9_gram141_left := by decide +kernel

def box27658_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram141_run0 0 0 0 7 (158281679986807) true).map Grid.toRows)
def box27658_9_gram141_right : Option (Grid 12) := box27658_9_gram141_rightRows.map Grid.ofRows
theorem box27658_9_gram141_right_eq : splitChild? row27658Orientation.signs box27658_9_gram141_run0 0 0 0 7 (158281679986807) true = box27658_9_gram141_right := by decide +kernel

theorem box27658_9_gram142_run : box27658_9_gram141_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram141_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram141_left

def box27658_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram141_left 0 0 1 7 (-91983619744444) false).map Grid.toRows)
def box27658_9_gram142_left : Option (Grid 12) := box27658_9_gram142_leftRows.map Grid.ofRows
theorem box27658_9_gram142_left_eq : splitChild? row27658Orientation.signs box27658_9_gram141_left 0 0 1 7 (-91983619744444) false = box27658_9_gram142_left := by decide +kernel

def box27658_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram141_left 0 0 1 7 (-91983619744444) true).map Grid.toRows)
def box27658_9_gram142_right : Option (Grid 12) := box27658_9_gram142_rightRows.map Grid.ofRows
theorem box27658_9_gram142_right_eq : splitChild? row27658Orientation.signs box27658_9_gram141_left 0 0 1 7 (-91983619744444) true = box27658_9_gram142_right := by decide +kernel

def box27658_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram142_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_9_gram144_run0 : Option (Grid 12) := box27658_9_gram144_run0Rows.map Grid.ofRows
theorem box27658_9_gram144_run0_eq : (box27658_9_gram142_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_9_gram144_run0 := by decide +kernel

theorem box27658_9_gram144_run : box27658_9_gram142_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_9_gram144_run0 :=
  box27658_9_gram144_run0_eq

def box27658_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram144_run0 0 0 0 7 (135849427602505) false).map Grid.toRows)
def box27658_9_gram144_left : Option (Grid 12) := box27658_9_gram144_leftRows.map Grid.ofRows
theorem box27658_9_gram144_left_eq : splitChild? row27658Orientation.signs box27658_9_gram144_run0 0 0 0 7 (135849427602505) false = box27658_9_gram144_left := by decide +kernel

def box27658_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram144_run0 0 0 0 7 (135849427602505) true).map Grid.toRows)
def box27658_9_gram144_right : Option (Grid 12) := box27658_9_gram144_rightRows.map Grid.ofRows
theorem box27658_9_gram144_right_eq : splitChild? row27658Orientation.signs box27658_9_gram144_run0 0 0 0 7 (135849427602505) true = box27658_9_gram144_right := by decide +kernel

theorem box27658_9_gram145_run : box27658_9_gram144_left.bind (run row27658Orientation.signs 0 0x0) = box27658_9_gram144_left :=
  run_from_zero row27658Orientation.signs 0 box27658_9_gram144_left

def box27658_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram144_left 0 0 1 7 (-80539250930689) false).map Grid.toRows)
def box27658_9_gram145_left : Option (Grid 12) := box27658_9_gram145_leftRows.map Grid.ofRows
theorem box27658_9_gram145_left_eq : splitChild? row27658Orientation.signs box27658_9_gram144_left 0 0 1 7 (-80539250930689) false = box27658_9_gram145_left := by decide +kernel

def box27658_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram144_left 0 0 1 7 (-80539250930689) true).map Grid.toRows)
def box27658_9_gram145_right : Option (Grid 12) := box27658_9_gram145_rightRows.map Grid.ofRows
theorem box27658_9_gram145_right_eq : splitChild? row27658Orientation.signs box27658_9_gram144_left 0 0 1 7 (-80539250930689) true = box27658_9_gram145_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
