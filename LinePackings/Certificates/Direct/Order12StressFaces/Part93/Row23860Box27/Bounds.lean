module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_27_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208775267882106, 208959985835573)))).map Grid.toRows)
def box23860_27_start : Option (Grid 12) := box23860_27_startRows.map Grid.ofRows
theorem box23860_27_start_eq : (some (angleStart row23860Pattern row23860Cuts (208775267882106, 208959985835573))) = box23860_27_start := by decide +kernel

def box23860_27_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_start.bind (run row23860Orientation.signs 1 0x2153))).map Grid.toRows)
def box23860_27_gram0_run0 : Option (Grid 12) := box23860_27_gram0_run0Rows.map Grid.ofRows
theorem box23860_27_gram0_run0_eq : (box23860_27_start.bind (run row23860Orientation.signs 1 0x2153)) = box23860_27_gram0_run0 := by decide +kernel

theorem box23860_27_gram0_run : box23860_27_start.bind (run row23860Orientation.signs 1 0x2153) = box23860_27_gram0_run0 :=
  box23860_27_gram0_run0_eq

def box23860_27_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram0_run0 0 0 1 11 (114842429460851) false).map Grid.toRows)
def box23860_27_gram0_left : Option (Grid 12) := box23860_27_gram0_leftRows.map Grid.ofRows
theorem box23860_27_gram0_left_eq : splitChild? row23860Orientation.signs box23860_27_gram0_run0 0 0 1 11 (114842429460851) false = box23860_27_gram0_left := by decide +kernel

def box23860_27_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram0_run0 0 0 1 11 (114842429460851) true).map Grid.toRows)
def box23860_27_gram0_right : Option (Grid 12) := box23860_27_gram0_rightRows.map Grid.ofRows
theorem box23860_27_gram0_right_eq : splitChild? row23860Orientation.signs box23860_27_gram0_run0 0 0 1 11 (114842429460851) true = box23860_27_gram0_right := by decide +kernel

def box23860_27_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_27_gram1_run0 : Option (Grid 12) := box23860_27_gram1_run0Rows.map Grid.ofRows
theorem box23860_27_gram1_run0_eq : (box23860_27_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_27_gram1_run0 := by decide +kernel

theorem box23860_27_gram1_run : box23860_27_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_27_gram1_run0 :=
  box23860_27_gram1_run0_eq

def box23860_27_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram1_run0 0 0 1 11 (71536257099527) false).map Grid.toRows)
def box23860_27_gram1_left : Option (Grid 12) := box23860_27_gram1_leftRows.map Grid.ofRows
theorem box23860_27_gram1_left_eq : splitChild? row23860Orientation.signs box23860_27_gram1_run0 0 0 1 11 (71536257099527) false = box23860_27_gram1_left := by decide +kernel

def box23860_27_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram1_run0 0 0 1 11 (71536257099527) true).map Grid.toRows)
def box23860_27_gram1_right : Option (Grid 12) := box23860_27_gram1_rightRows.map Grid.ofRows
theorem box23860_27_gram1_right_eq : splitChild? row23860Orientation.signs box23860_27_gram1_run0 0 0 1 11 (71536257099527) true = box23860_27_gram1_right := by decide +kernel

theorem box23860_27_gram3_run : box23860_27_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram1_right

def box23860_27_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram1_right 0 0 0 5 (168078407349572) false).map Grid.toRows)
def box23860_27_gram3_left : Option (Grid 12) := box23860_27_gram3_leftRows.map Grid.ofRows
theorem box23860_27_gram3_left_eq : splitChild? row23860Orientation.signs box23860_27_gram1_right 0 0 0 5 (168078407349572) false = box23860_27_gram3_left := by decide +kernel

def box23860_27_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram1_right 0 0 0 5 (168078407349572) true).map Grid.toRows)
def box23860_27_gram3_right : Option (Grid 12) := box23860_27_gram3_rightRows.map Grid.ofRows
theorem box23860_27_gram3_right_eq : splitChild? row23860Orientation.signs box23860_27_gram1_right 0 0 0 5 (168078407349572) true = box23860_27_gram3_right := by decide +kernel

theorem box23860_27_gram5_run : box23860_27_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram3_right

def box23860_27_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram3_right 0 0 1 11 (93189343280189) false).map Grid.toRows)
def box23860_27_gram5_left : Option (Grid 12) := box23860_27_gram5_leftRows.map Grid.ofRows
theorem box23860_27_gram5_left_eq : splitChild? row23860Orientation.signs box23860_27_gram3_right 0 0 1 11 (93189343280189) false = box23860_27_gram5_left := by decide +kernel

def box23860_27_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram3_right 0 0 1 11 (93189343280189) true).map Grid.toRows)
def box23860_27_gram5_right : Option (Grid 12) := box23860_27_gram5_rightRows.map Grid.ofRows
theorem box23860_27_gram5_right_eq : splitChild? row23860Orientation.signs box23860_27_gram3_right 0 0 1 11 (93189343280189) true = box23860_27_gram5_right := by decide +kernel

def box23860_27_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_27_gram6_run0 : Option (Grid 12) := box23860_27_gram6_run0Rows.map Grid.ofRows
theorem box23860_27_gram6_run0_eq : (box23860_27_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_27_gram6_run0 := by decide +kernel

theorem box23860_27_gram6_run : box23860_27_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_27_gram6_run0 :=
  box23860_27_gram6_run0_eq

def box23860_27_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_run0 0 0 0 5 (188519196592572) false).map Grid.toRows)
def box23860_27_gram6_left : Option (Grid 12) := box23860_27_gram6_leftRows.map Grid.ofRows
theorem box23860_27_gram6_left_eq : splitChild? row23860Orientation.signs box23860_27_gram6_run0 0 0 0 5 (188519196592572) false = box23860_27_gram6_left := by decide +kernel

def box23860_27_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_run0 0 0 0 5 (188519196592572) true).map Grid.toRows)
def box23860_27_gram6_right : Option (Grid 12) := box23860_27_gram6_rightRows.map Grid.ofRows
theorem box23860_27_gram6_right_eq : splitChild? row23860Orientation.signs box23860_27_gram6_run0 0 0 0 5 (188519196592572) true = box23860_27_gram6_right := by decide +kernel

theorem box23860_27_gram7_run : box23860_27_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram6_left

def box23860_27_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_left 0 0 1 11 (82362800189858) false).map Grid.toRows)
def box23860_27_gram7_left : Option (Grid 12) := box23860_27_gram7_leftRows.map Grid.ofRows
theorem box23860_27_gram7_left_eq : splitChild? row23860Orientation.signs box23860_27_gram6_left 0 0 1 11 (82362800189858) false = box23860_27_gram7_left := by decide +kernel

def box23860_27_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_left 0 0 1 11 (82362800189858) true).map Grid.toRows)
def box23860_27_gram7_right : Option (Grid 12) := box23860_27_gram7_rightRows.map Grid.ofRows
theorem box23860_27_gram7_right_eq : splitChild? row23860Orientation.signs box23860_27_gram6_left 0 0 1 11 (82362800189858) true = box23860_27_gram7_right := by decide +kernel

def box23860_27_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram7_left.bind (run row23860Orientation.signs 8 0x42536052651061b5a5b461b054b1b051))).map Grid.toRows)
def box23860_27_gram8_run0 : Option (Grid 12) := box23860_27_gram8_run0Rows.map Grid.ofRows
theorem box23860_27_gram8_run0_eq : (box23860_27_gram7_left.bind (run row23860Orientation.signs 8 0x42536052651061b5a5b461b054b1b051)) = box23860_27_gram8_run0 := by decide +kernel

theorem box23860_27_gram8_run : box23860_27_gram7_left.bind (run row23860Orientation.signs 8 0x42536052651061b5a5b461b054b1b051) = box23860_27_gram8_run0 :=
  box23860_27_gram8_run0_eq

def box23860_27_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram8_run0 0 0 0 5 (178298801971072) false).map Grid.toRows)
def box23860_27_gram8_left : Option (Grid 12) := box23860_27_gram8_leftRows.map Grid.ofRows
theorem box23860_27_gram8_left_eq : splitChild? row23860Orientation.signs box23860_27_gram8_run0 0 0 0 5 (178298801971072) false = box23860_27_gram8_left := by decide +kernel

def box23860_27_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram8_run0 0 0 0 5 (178298801971072) true).map Grid.toRows)
def box23860_27_gram8_right : Option (Grid 12) := box23860_27_gram8_rightRows.map Grid.ofRows
theorem box23860_27_gram8_right_eq : splitChild? row23860Orientation.signs box23860_27_gram8_run0 0 0 0 5 (178298801971072) true = box23860_27_gram8_right := by decide +kernel

def box23860_27_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051))).map Grid.toRows)
def box23860_27_gram29_run0 : Option (Grid 12) := box23860_27_gram29_run0Rows.map Grid.ofRows
theorem box23860_27_gram29_run0_eq : (box23860_27_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051)) = box23860_27_gram29_run0 := by decide +kernel

theorem box23860_27_gram29_run : box23860_27_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051) = box23860_27_gram29_run0 :=
  box23860_27_gram29_run0_eq

def box23860_27_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram29_run0 0 0 0 5 (178298801971072) false).map Grid.toRows)
def box23860_27_gram29_left : Option (Grid 12) := box23860_27_gram29_leftRows.map Grid.ofRows
theorem box23860_27_gram29_left_eq : splitChild? row23860Orientation.signs box23860_27_gram29_run0 0 0 0 5 (178298801971072) false = box23860_27_gram29_left := by decide +kernel

def box23860_27_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram29_run0 0 0 0 5 (178298801971072) true).map Grid.toRows)
def box23860_27_gram29_right : Option (Grid 12) := box23860_27_gram29_rightRows.map Grid.ofRows
theorem box23860_27_gram29_right_eq : splitChild? row23860Orientation.signs box23860_27_gram29_run0 0 0 0 5 (178298801971072) true = box23860_27_gram29_right := by decide +kernel

theorem box23860_27_gram54_run : box23860_27_gram6_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram6_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram6_right

def box23860_27_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_right 0 0 1 11 (82362800189858) false).map Grid.toRows)
def box23860_27_gram54_left : Option (Grid 12) := box23860_27_gram54_leftRows.map Grid.ofRows
theorem box23860_27_gram54_left_eq : splitChild? row23860Orientation.signs box23860_27_gram6_right 0 0 1 11 (82362800189858) false = box23860_27_gram54_left := by decide +kernel

def box23860_27_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram6_right 0 0 1 11 (82362800189858) true).map Grid.toRows)
def box23860_27_gram54_right : Option (Grid 12) := box23860_27_gram54_rightRows.map Grid.ofRows
theorem box23860_27_gram54_right_eq : splitChild? row23860Orientation.signs box23860_27_gram6_right 0 0 1 11 (82362800189858) true = box23860_27_gram54_right := by decide +kernel

def box23860_27_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram54_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_27_gram55_run0 : Option (Grid 12) := box23860_27_gram55_run0Rows.map Grid.ofRows
theorem box23860_27_gram55_run0_eq : (box23860_27_gram54_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_27_gram55_run0 := by decide +kernel

theorem box23860_27_gram55_run : box23860_27_gram54_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_27_gram55_run0 :=
  box23860_27_gram55_run0_eq

def box23860_27_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram55_run0 0 0 0 5 (198739591214072) false).map Grid.toRows)
def box23860_27_gram55_left : Option (Grid 12) := box23860_27_gram55_leftRows.map Grid.ofRows
theorem box23860_27_gram55_left_eq : splitChild? row23860Orientation.signs box23860_27_gram55_run0 0 0 0 5 (198739591214072) false = box23860_27_gram55_left := by decide +kernel

def box23860_27_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram55_run0 0 0 0 5 (198739591214072) true).map Grid.toRows)
def box23860_27_gram55_right : Option (Grid 12) := box23860_27_gram55_rightRows.map Grid.ofRows
theorem box23860_27_gram55_right_eq : splitChild? row23860Orientation.signs box23860_27_gram55_run0 0 0 0 5 (198739591214072) true = box23860_27_gram55_right := by decide +kernel

theorem box23860_27_gram78_run : box23860_27_gram54_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram54_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram54_right

def box23860_27_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram54_right 0 0 0 5 (198739591214072) false).map Grid.toRows)
def box23860_27_gram78_left : Option (Grid 12) := box23860_27_gram78_leftRows.map Grid.ofRows
theorem box23860_27_gram78_left_eq : splitChild? row23860Orientation.signs box23860_27_gram54_right 0 0 0 5 (198739591214072) false = box23860_27_gram78_left := by decide +kernel

def box23860_27_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram54_right 0 0 0 5 (198739591214072) true).map Grid.toRows)
def box23860_27_gram78_right : Option (Grid 12) := box23860_27_gram78_rightRows.map Grid.ofRows
theorem box23860_27_gram78_right_eq : splitChild? row23860Orientation.signs box23860_27_gram54_right 0 0 0 5 (198739591214072) true = box23860_27_gram78_right := by decide +kernel

def box23860_27_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram78_left.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_27_gram79_run0 : Option (Grid 12) := box23860_27_gram79_run0Rows.map Grid.ofRows
theorem box23860_27_gram79_run0_eq : (box23860_27_gram78_left.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_27_gram79_run0 := by decide +kernel

theorem box23860_27_gram79_run : box23860_27_gram78_left.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_27_gram79_run0 :=
  box23860_27_gram79_run0_eq

def box23860_27_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram79_run0 0 0 1 11 (87776071735023) false).map Grid.toRows)
def box23860_27_gram79_left : Option (Grid 12) := box23860_27_gram79_leftRows.map Grid.ofRows
theorem box23860_27_gram79_left_eq : splitChild? row23860Orientation.signs box23860_27_gram79_run0 0 0 1 11 (87776071735023) false = box23860_27_gram79_left := by decide +kernel

def box23860_27_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram79_run0 0 0 1 11 (87776071735023) true).map Grid.toRows)
def box23860_27_gram79_right : Option (Grid 12) := box23860_27_gram79_rightRows.map Grid.ofRows
theorem box23860_27_gram79_right_eq : splitChild? row23860Orientation.signs box23860_27_gram79_run0 0 0 1 11 (87776071735023) true = box23860_27_gram79_right := by decide +kernel

def box23860_27_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram78_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_27_gram94_run0 : Option (Grid 12) := box23860_27_gram94_run0Rows.map Grid.ofRows
theorem box23860_27_gram94_run0_eq : (box23860_27_gram78_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_27_gram94_run0 := by decide +kernel

theorem box23860_27_gram94_run : box23860_27_gram78_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_27_gram94_run0 :=
  box23860_27_gram94_run0_eq

def box23860_27_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram94_run0 0 0 1 11 (87776071735023) false).map Grid.toRows)
def box23860_27_gram94_left : Option (Grid 12) := box23860_27_gram94_leftRows.map Grid.ofRows
theorem box23860_27_gram94_left_eq : splitChild? row23860Orientation.signs box23860_27_gram94_run0 0 0 1 11 (87776071735023) false = box23860_27_gram94_left := by decide +kernel

def box23860_27_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram94_run0 0 0 1 11 (87776071735023) true).map Grid.toRows)
def box23860_27_gram94_right : Option (Grid 12) := box23860_27_gram94_rightRows.map Grid.ofRows
theorem box23860_27_gram94_right_eq : splitChild? row23860Orientation.signs box23860_27_gram94_run0 0 0 1 11 (87776071735023) true = box23860_27_gram94_right := by decide +kernel

def box23860_27_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_27_gram109_run0 : Option (Grid 12) := box23860_27_gram109_run0Rows.map Grid.ofRows
theorem box23860_27_gram109_run0_eq : (box23860_27_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_27_gram109_run0 := by decide +kernel

theorem box23860_27_gram109_run : box23860_27_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_27_gram109_run0 :=
  box23860_27_gram109_run0_eq

def box23860_27_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram109_run0 0 0 0 5 (188519196592572) false).map Grid.toRows)
def box23860_27_gram109_left : Option (Grid 12) := box23860_27_gram109_leftRows.map Grid.ofRows
theorem box23860_27_gram109_left_eq : splitChild? row23860Orientation.signs box23860_27_gram109_run0 0 0 0 5 (188519196592572) false = box23860_27_gram109_left := by decide +kernel

def box23860_27_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram109_run0 0 0 0 5 (188519196592572) true).map Grid.toRows)
def box23860_27_gram109_right : Option (Grid 12) := box23860_27_gram109_rightRows.map Grid.ofRows
theorem box23860_27_gram109_right_eq : splitChild? row23860Orientation.signs box23860_27_gram109_run0 0 0 0 5 (188519196592572) true = box23860_27_gram109_right := by decide +kernel

def box23860_27_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram109_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051))).map Grid.toRows)
def box23860_27_gram110_run0 : Option (Grid 12) := box23860_27_gram110_run0Rows.map Grid.ofRows
theorem box23860_27_gram110_run0_eq : (box23860_27_gram109_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051)) = box23860_27_gram110_run0 := by decide +kernel

theorem box23860_27_gram110_run : box23860_27_gram109_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051) = box23860_27_gram110_run0 :=
  box23860_27_gram110_run0_eq

def box23860_27_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram110_run0 0 0 1 11 (104015886370520) false).map Grid.toRows)
def box23860_27_gram110_left : Option (Grid 12) := box23860_27_gram110_leftRows.map Grid.ofRows
theorem box23860_27_gram110_left_eq : splitChild? row23860Orientation.signs box23860_27_gram110_run0 0 0 1 11 (104015886370520) false = box23860_27_gram110_left := by decide +kernel

def box23860_27_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram110_run0 0 0 1 11 (104015886370520) true).map Grid.toRows)
def box23860_27_gram110_right : Option (Grid 12) := box23860_27_gram110_rightRows.map Grid.ofRows
theorem box23860_27_gram110_right_eq : splitChild? row23860Orientation.signs box23860_27_gram110_run0 0 0 1 11 (104015886370520) true = box23860_27_gram110_right := by decide +kernel

def box23860_27_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram110_left.bind (run row23860Orientation.signs 3 0x4310405154b1))).map Grid.toRows)
def box23860_27_gram111_run0 : Option (Grid 12) := box23860_27_gram111_run0Rows.map Grid.ofRows
theorem box23860_27_gram111_run0_eq : (box23860_27_gram110_left.bind (run row23860Orientation.signs 3 0x4310405154b1)) = box23860_27_gram111_run0 := by decide +kernel

theorem box23860_27_gram111_run : box23860_27_gram110_left.bind (run row23860Orientation.signs 3 0x4310405154b1) = box23860_27_gram111_run0 :=
  box23860_27_gram111_run0_eq

def box23860_27_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram111_run0 0 0 0 5 (178298801971072) false).map Grid.toRows)
def box23860_27_gram111_left : Option (Grid 12) := box23860_27_gram111_leftRows.map Grid.ofRows
theorem box23860_27_gram111_left_eq : splitChild? row23860Orientation.signs box23860_27_gram111_run0 0 0 0 5 (178298801971072) false = box23860_27_gram111_left := by decide +kernel

def box23860_27_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram111_run0 0 0 0 5 (178298801971072) true).map Grid.toRows)
def box23860_27_gram111_right : Option (Grid 12) := box23860_27_gram111_rightRows.map Grid.ofRows
theorem box23860_27_gram111_right_eq : splitChild? row23860Orientation.signs box23860_27_gram111_run0 0 0 0 5 (178298801971072) true = box23860_27_gram111_right := by decide +kernel

theorem box23860_27_gram135_run : box23860_27_gram109_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram109_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram109_right

def box23860_27_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram109_right 0 0 1 11 (104015886370520) false).map Grid.toRows)
def box23860_27_gram135_left : Option (Grid 12) := box23860_27_gram135_leftRows.map Grid.ofRows
theorem box23860_27_gram135_left_eq : splitChild? row23860Orientation.signs box23860_27_gram109_right 0 0 1 11 (104015886370520) false = box23860_27_gram135_left := by decide +kernel

def box23860_27_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram109_right 0 0 1 11 (104015886370520) true).map Grid.toRows)
def box23860_27_gram135_right : Option (Grid 12) := box23860_27_gram135_rightRows.map Grid.ofRows
theorem box23860_27_gram135_right_eq : splitChild? row23860Orientation.signs box23860_27_gram109_right 0 0 1 11 (104015886370520) true = box23860_27_gram135_right := by decide +kernel

def box23860_27_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram135_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_27_gram136_run0 : Option (Grid 12) := box23860_27_gram136_run0Rows.map Grid.ofRows
theorem box23860_27_gram136_run0_eq : (box23860_27_gram135_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_27_gram136_run0 := by decide +kernel

theorem box23860_27_gram136_run : box23860_27_gram135_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_27_gram136_run0 :=
  box23860_27_gram136_run0_eq

def box23860_27_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram136_run0 0 0 0 5 (198739591214072) false).map Grid.toRows)
def box23860_27_gram136_left : Option (Grid 12) := box23860_27_gram136_leftRows.map Grid.ofRows
theorem box23860_27_gram136_left_eq : splitChild? row23860Orientation.signs box23860_27_gram136_run0 0 0 0 5 (198739591214072) false = box23860_27_gram136_left := by decide +kernel

def box23860_27_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram136_run0 0 0 0 5 (198739591214072) true).map Grid.toRows)
def box23860_27_gram136_right : Option (Grid 12) := box23860_27_gram136_rightRows.map Grid.ofRows
theorem box23860_27_gram136_right_eq : splitChild? row23860Orientation.signs box23860_27_gram136_run0 0 0 0 5 (198739591214072) true = box23860_27_gram136_right := by decide +kernel

def box23860_27_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram136_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310))).map Grid.toRows)
def box23860_27_gram137_run0 : Option (Grid 12) := box23860_27_gram137_run0Rows.map Grid.ofRows
theorem box23860_27_gram137_run0_eq : (box23860_27_gram136_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310)) = box23860_27_gram137_run0 := by decide +kernel

theorem box23860_27_gram137_run : box23860_27_gram136_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310) = box23860_27_gram137_run0 :=
  box23860_27_gram137_run0_eq

def box23860_27_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram137_run0 0 0 1 11 (98602614825354) false).map Grid.toRows)
def box23860_27_gram137_left : Option (Grid 12) := box23860_27_gram137_leftRows.map Grid.ofRows
theorem box23860_27_gram137_left_eq : splitChild? row23860Orientation.signs box23860_27_gram137_run0 0 0 1 11 (98602614825354) false = box23860_27_gram137_left := by decide +kernel

def box23860_27_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram137_run0 0 0 1 11 (98602614825354) true).map Grid.toRows)
def box23860_27_gram137_right : Option (Grid 12) := box23860_27_gram137_rightRows.map Grid.ofRows
theorem box23860_27_gram137_right_eq : splitChild? row23860Orientation.signs box23860_27_gram137_run0 0 0 1 11 (98602614825354) true = box23860_27_gram137_right := by decide +kernel

def box23860_27_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram136_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_27_gram152_run0 : Option (Grid 12) := box23860_27_gram152_run0Rows.map Grid.ofRows
theorem box23860_27_gram152_run0_eq : (box23860_27_gram136_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_27_gram152_run0 := by decide +kernel

theorem box23860_27_gram152_run : box23860_27_gram136_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_27_gram152_run0 :=
  box23860_27_gram152_run0_eq

def box23860_27_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram152_run0 0 0 1 11 (98602614825354) false).map Grid.toRows)
def box23860_27_gram152_left : Option (Grid 12) := box23860_27_gram152_leftRows.map Grid.ofRows
theorem box23860_27_gram152_left_eq : splitChild? row23860Orientation.signs box23860_27_gram152_run0 0 0 1 11 (98602614825354) false = box23860_27_gram152_left := by decide +kernel

def box23860_27_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram152_run0 0 0 1 11 (98602614825354) true).map Grid.toRows)
def box23860_27_gram152_right : Option (Grid 12) := box23860_27_gram152_rightRows.map Grid.ofRows
theorem box23860_27_gram152_right_eq : splitChild? row23860Orientation.signs box23860_27_gram152_run0 0 0 1 11 (98602614825354) true = box23860_27_gram152_right := by decide +kernel

def box23860_27_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram135_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_27_gram167_run0 : Option (Grid 12) := box23860_27_gram167_run0Rows.map Grid.ofRows
theorem box23860_27_gram167_run0_eq : (box23860_27_gram135_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_27_gram167_run0 := by decide +kernel

theorem box23860_27_gram167_run : box23860_27_gram135_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_27_gram167_run0 :=
  box23860_27_gram167_run0_eq

def box23860_27_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram167_run0 0 0 0 5 (198739591214072) false).map Grid.toRows)
def box23860_27_gram167_left : Option (Grid 12) := box23860_27_gram167_leftRows.map Grid.ofRows
theorem box23860_27_gram167_left_eq : splitChild? row23860Orientation.signs box23860_27_gram167_run0 0 0 0 5 (198739591214072) false = box23860_27_gram167_left := by decide +kernel

def box23860_27_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram167_run0 0 0 0 5 (198739591214072) true).map Grid.toRows)
def box23860_27_gram167_right : Option (Grid 12) := box23860_27_gram167_rightRows.map Grid.ofRows
theorem box23860_27_gram167_right_eq : splitChild? row23860Orientation.signs box23860_27_gram167_run0 0 0 0 5 (198739591214072) true = box23860_27_gram167_right := by decide +kernel

def box23860_27_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram167_right.bind (run row23860Orientation.signs 3 0x845343515310))).map Grid.toRows)
def box23860_27_gram175_run0 : Option (Grid 12) := box23860_27_gram175_run0Rows.map Grid.ofRows
theorem box23860_27_gram175_run0_eq : (box23860_27_gram167_right.bind (run row23860Orientation.signs 3 0x845343515310)) = box23860_27_gram175_run0 := by decide +kernel

theorem box23860_27_gram175_run : box23860_27_gram167_right.bind (run row23860Orientation.signs 3 0x845343515310) = box23860_27_gram175_run0 :=
  box23860_27_gram175_run0_eq

def box23860_27_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram175_run0 0 0 1 11 (109429157915685) false).map Grid.toRows)
def box23860_27_gram175_left : Option (Grid 12) := box23860_27_gram175_leftRows.map Grid.ofRows
theorem box23860_27_gram175_left_eq : splitChild? row23860Orientation.signs box23860_27_gram175_run0 0 0 1 11 (109429157915685) false = box23860_27_gram175_left := by decide +kernel

def box23860_27_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram175_run0 0 0 1 11 (109429157915685) true).map Grid.toRows)
def box23860_27_gram175_right : Option (Grid 12) := box23860_27_gram175_rightRows.map Grid.ofRows
theorem box23860_27_gram175_right_eq : splitChild? row23860Orientation.signs box23860_27_gram175_run0 0 0 1 11 (109429157915685) true = box23860_27_gram175_right := by decide +kernel

def box23860_27_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_27_gram186_run0 : Option (Grid 12) := box23860_27_gram186_run0Rows.map Grid.ofRows
theorem box23860_27_gram186_run0_eq : (box23860_27_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_27_gram186_run0 := by decide +kernel

theorem box23860_27_gram186_run : box23860_27_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_27_gram186_run0 :=
  box23860_27_gram186_run0_eq

def box23860_27_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram186_run0 0 0 1 11 (158148601822175) false).map Grid.toRows)
def box23860_27_gram186_left : Option (Grid 12) := box23860_27_gram186_leftRows.map Grid.ofRows
theorem box23860_27_gram186_left_eq : splitChild? row23860Orientation.signs box23860_27_gram186_run0 0 0 1 11 (158148601822175) false = box23860_27_gram186_left := by decide +kernel

def box23860_27_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram186_run0 0 0 1 11 (158148601822175) true).map Grid.toRows)
def box23860_27_gram186_right : Option (Grid 12) := box23860_27_gram186_rightRows.map Grid.ofRows
theorem box23860_27_gram186_right_eq : splitChild? row23860Orientation.signs box23860_27_gram186_run0 0 0 1 11 (158148601822175) true = box23860_27_gram186_right := by decide +kernel

theorem box23860_27_gram187_run : box23860_27_gram186_left.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram186_left :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram186_left

def box23860_27_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram186_left 0 0 0 5 (168078407349572) false).map Grid.toRows)
def box23860_27_gram187_left : Option (Grid 12) := box23860_27_gram187_leftRows.map Grid.ofRows
theorem box23860_27_gram187_left_eq : splitChild? row23860Orientation.signs box23860_27_gram186_left 0 0 0 5 (168078407349572) false = box23860_27_gram187_left := by decide +kernel

def box23860_27_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram186_left 0 0 0 5 (168078407349572) true).map Grid.toRows)
def box23860_27_gram187_right : Option (Grid 12) := box23860_27_gram187_rightRows.map Grid.ofRows
theorem box23860_27_gram187_right_eq : splitChild? row23860Orientation.signs box23860_27_gram186_left 0 0 0 5 (168078407349572) true = box23860_27_gram187_right := by decide +kernel

theorem box23860_27_gram189_run : box23860_27_gram187_right.bind (run row23860Orientation.signs 0 0x0) = box23860_27_gram187_right :=
  run_from_zero row23860Orientation.signs 0 box23860_27_gram187_right

def box23860_27_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram187_right 0 0 1 11 (136495515641513) false).map Grid.toRows)
def box23860_27_gram189_left : Option (Grid 12) := box23860_27_gram189_leftRows.map Grid.ofRows
theorem box23860_27_gram189_left_eq : splitChild? row23860Orientation.signs box23860_27_gram187_right 0 0 1 11 (136495515641513) false = box23860_27_gram189_left := by decide +kernel

def box23860_27_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram187_right 0 0 1 11 (136495515641513) true).map Grid.toRows)
def box23860_27_gram189_right : Option (Grid 12) := box23860_27_gram189_rightRows.map Grid.ofRows
theorem box23860_27_gram189_right_eq : splitChild? row23860Orientation.signs box23860_27_gram187_right 0 0 1 11 (136495515641513) true = box23860_27_gram189_right := by decide +kernel

def box23860_27_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram189_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_27_gram190_run0 : Option (Grid 12) := box23860_27_gram190_run0Rows.map Grid.ofRows
theorem box23860_27_gram190_run0_eq : (box23860_27_gram189_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_27_gram190_run0 := by decide +kernel

theorem box23860_27_gram190_run : box23860_27_gram189_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_27_gram190_run0 :=
  box23860_27_gram190_run0_eq

def box23860_27_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram190_run0 0 0 0 5 (188519196592572) false).map Grid.toRows)
def box23860_27_gram190_left : Option (Grid 12) := box23860_27_gram190_leftRows.map Grid.ofRows
theorem box23860_27_gram190_left_eq : splitChild? row23860Orientation.signs box23860_27_gram190_run0 0 0 0 5 (188519196592572) false = box23860_27_gram190_left := by decide +kernel

def box23860_27_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram190_run0 0 0 0 5 (188519196592572) true).map Grid.toRows)
def box23860_27_gram190_right : Option (Grid 12) := box23860_27_gram190_rightRows.map Grid.ofRows
theorem box23860_27_gram190_right_eq : splitChild? row23860Orientation.signs box23860_27_gram190_run0 0 0 0 5 (188519196592572) true = box23860_27_gram190_right := by decide +kernel

def box23860_27_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram190_right.bind (run row23860Orientation.signs 1 0x7385))).map Grid.toRows)
def box23860_27_gram198_run0 : Option (Grid 12) := box23860_27_gram198_run0Rows.map Grid.ofRows
theorem box23860_27_gram198_run0_eq : (box23860_27_gram190_right.bind (run row23860Orientation.signs 1 0x7385)) = box23860_27_gram198_run0 := by decide +kernel

theorem box23860_27_gram198_run : box23860_27_gram190_right.bind (run row23860Orientation.signs 1 0x7385) = box23860_27_gram198_run0 :=
  box23860_27_gram198_run0_eq

def box23860_27_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram198_run0 0 0 1 11 (125668972551182) false).map Grid.toRows)
def box23860_27_gram198_left : Option (Grid 12) := box23860_27_gram198_leftRows.map Grid.ofRows
theorem box23860_27_gram198_left_eq : splitChild? row23860Orientation.signs box23860_27_gram198_run0 0 0 1 11 (125668972551182) false = box23860_27_gram198_left := by decide +kernel

def box23860_27_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram198_run0 0 0 1 11 (125668972551182) true).map Grid.toRows)
def box23860_27_gram198_right : Option (Grid 12) := box23860_27_gram198_rightRows.map Grid.ofRows
theorem box23860_27_gram198_right_eq : splitChild? row23860Orientation.signs box23860_27_gram198_run0 0 0 1 11 (125668972551182) true = box23860_27_gram198_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
