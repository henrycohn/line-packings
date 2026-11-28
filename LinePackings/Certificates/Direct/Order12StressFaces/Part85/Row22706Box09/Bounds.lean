module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box22706_9_start : Option (Grid 12) := box22706_9_startRows.map Grid.ofRows
theorem box22706_9_start_eq : (some (angleStart row22706Pattern row22706Cuts (207112806300908, 207482242207841))) = box22706_9_start := by decide +kernel

def box22706_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_start.bind (run row22706Orientation.signs 13 0x5031502121303210215385715371735132518531649021303210))).map Grid.toRows)
def box22706_9_gram0_run0 : Option (Grid 12) := box22706_9_gram0_run0Rows.map Grid.ofRows
theorem box22706_9_gram0_run0_eq : (box22706_9_start.bind (run row22706Orientation.signs 13 0x5031502121303210215385715371735132518531649021303210)) = box22706_9_gram0_run0 := by decide +kernel

theorem box22706_9_gram0_run : box22706_9_start.bind (run row22706Orientation.signs 13 0x5031502121303210215385715371735132518531649021303210) = box22706_9_gram0_run0 :=
  box22706_9_gram0_run0_eq

def box22706_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram0_run0 0 0 4 5 (117001101917044) false).map Grid.toRows)
def box22706_9_gram0_left : Option (Grid 12) := box22706_9_gram0_leftRows.map Grid.ofRows
theorem box22706_9_gram0_left_eq : splitChild? row22706Orientation.signs box22706_9_gram0_run0 0 0 4 5 (117001101917044) false = box22706_9_gram0_left := by decide +kernel

def box22706_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram0_run0 0 0 4 5 (117001101917044) true).map Grid.toRows)
def box22706_9_gram0_right : Option (Grid 12) := box22706_9_gram0_rightRows.map Grid.ofRows
theorem box22706_9_gram0_right_eq : splitChild? row22706Orientation.signs box22706_9_gram0_run0 0 0 4 5 (117001101917044) true = box22706_9_gram0_right := by decide +kernel

def box22706_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215332107532213032102153213032102153))).map Grid.toRows)
def box22706_9_gram1_run0 : Option (Grid 12) := box22706_9_gram1_run0Rows.map Grid.ofRows
theorem box22706_9_gram1_run0_eq : (box22706_9_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215332107532213032102153213032102153)) = box22706_9_gram1_run0 := by decide +kernel

theorem box22706_9_gram1_run : box22706_9_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215332107532213032102153213032102153) = box22706_9_gram1_run0 :=
  box22706_9_gram1_run0_eq

def box22706_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram1_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
def box22706_9_gram1_left : Option (Grid 12) := box22706_9_gram1_leftRows.map Grid.ofRows
theorem box22706_9_gram1_left_eq : splitChild? row22706Orientation.signs box22706_9_gram1_run0 0 0 4 5 (72287998934570) false = box22706_9_gram1_left := by decide +kernel

def box22706_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram1_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
def box22706_9_gram1_right : Option (Grid 12) := box22706_9_gram1_rightRows.map Grid.ofRows
theorem box22706_9_gram1_right_eq : splitChild? row22706Orientation.signs box22706_9_gram1_run0 0 0 4 5 (72287998934570) true = box22706_9_gram1_right := by decide +kernel

def box22706_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_9_gram3_run0 : Option (Grid 12) := box22706_9_gram3_run0Rows.map Grid.ofRows
theorem box22706_9_gram3_run0_eq : (box22706_9_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_9_gram3_run0 := by decide +kernel

theorem box22706_9_gram3_run : box22706_9_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_9_gram3_run0 :=
  box22706_9_gram3_run0_eq

def box22706_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram3_run0 0 0 0 5 (166794288464647) false).map Grid.toRows)
def box22706_9_gram3_left : Option (Grid 12) := box22706_9_gram3_leftRows.map Grid.ofRows
theorem box22706_9_gram3_left_eq : splitChild? row22706Orientation.signs box22706_9_gram3_run0 0 0 0 5 (166794288464647) false = box22706_9_gram3_left := by decide +kernel

def box22706_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram3_run0 0 0 0 5 (166794288464647) true).map Grid.toRows)
def box22706_9_gram3_right : Option (Grid 12) := box22706_9_gram3_rightRows.map Grid.ofRows
theorem box22706_9_gram3_right_eq : splitChild? row22706Orientation.signs box22706_9_gram3_run0 0 0 0 5 (166794288464647) true = box22706_9_gram3_right := by decide +kernel

theorem box22706_9_gram5_run : box22706_9_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_9_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_9_gram3_right

def box22706_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram3_right 0 0 4 5 (94644550425807) false).map Grid.toRows)
def box22706_9_gram5_left : Option (Grid 12) := box22706_9_gram5_leftRows.map Grid.ofRows
theorem box22706_9_gram5_left_eq : splitChild? row22706Orientation.signs box22706_9_gram3_right 0 0 4 5 (94644550425807) false = box22706_9_gram5_left := by decide +kernel

def box22706_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram3_right 0 0 4 5 (94644550425807) true).map Grid.toRows)
def box22706_9_gram5_right : Option (Grid 12) := box22706_9_gram5_rightRows.map Grid.ofRows
theorem box22706_9_gram5_right_eq : splitChild? row22706Orientation.signs box22706_9_gram3_right 0 0 4 5 (94644550425807) true = box22706_9_gram5_right := by decide +kernel

def box22706_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram0_right.bind (run row22706Orientation.signs 12 0x213032102153321021303210215332102153213032102153))).map Grid.toRows)
def box22706_9_gram32_run0 : Option (Grid 12) := box22706_9_gram32_run0Rows.map Grid.ofRows
theorem box22706_9_gram32_run0_eq : (box22706_9_gram0_right.bind (run row22706Orientation.signs 12 0x213032102153321021303210215332102153213032102153)) = box22706_9_gram32_run0 := by decide +kernel

theorem box22706_9_gram32_run : box22706_9_gram0_right.bind (run row22706Orientation.signs 12 0x213032102153321021303210215332102153213032102153) = box22706_9_gram32_run0 :=
  box22706_9_gram32_run0_eq

def box22706_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram32_run0 0 0 4 5 (161714204899518) false).map Grid.toRows)
def box22706_9_gram32_left : Option (Grid 12) := box22706_9_gram32_leftRows.map Grid.ofRows
theorem box22706_9_gram32_left_eq : splitChild? row22706Orientation.signs box22706_9_gram32_run0 0 0 4 5 (161714204899518) false = box22706_9_gram32_left := by decide +kernel

def box22706_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram32_run0 0 0 4 5 (161714204899518) true).map Grid.toRows)
def box22706_9_gram32_right : Option (Grid 12) := box22706_9_gram32_rightRows.map Grid.ofRows
theorem box22706_9_gram32_right_eq : splitChild? row22706Orientation.signs box22706_9_gram32_run0 0 0 4 5 (161714204899518) true = box22706_9_gram32_right := by decide +kernel

def box22706_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram32_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_9_gram33_run0 : Option (Grid 12) := box22706_9_gram33_run0Rows.map Grid.ofRows
theorem box22706_9_gram33_run0_eq : (box22706_9_gram32_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_9_gram33_run0 := by decide +kernel

theorem box22706_9_gram33_run : box22706_9_gram32_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_9_gram33_run0 :=
  box22706_9_gram33_run0_eq

def box22706_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram33_run0 0 0 0 5 (166794288464647) false).map Grid.toRows)
def box22706_9_gram33_left : Option (Grid 12) := box22706_9_gram33_leftRows.map Grid.ofRows
theorem box22706_9_gram33_left_eq : splitChild? row22706Orientation.signs box22706_9_gram33_run0 0 0 0 5 (166794288464647) false = box22706_9_gram33_left := by decide +kernel

def box22706_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram33_run0 0 0 0 5 (166794288464647) true).map Grid.toRows)
def box22706_9_gram33_right : Option (Grid 12) := box22706_9_gram33_rightRows.map Grid.ofRows
theorem box22706_9_gram33_right_eq : splitChild? row22706Orientation.signs box22706_9_gram33_run0 0 0 0 5 (166794288464647) true = box22706_9_gram33_right := by decide +kernel

def box22706_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram33_right.bind (run row22706Orientation.signs 5 0xa34164904390a0514051))).map Grid.toRows)
def box22706_9_gram35_run0 : Option (Grid 12) := box22706_9_gram35_run0Rows.map Grid.ofRows
theorem box22706_9_gram35_run0_eq : (box22706_9_gram33_right.bind (run row22706Orientation.signs 5 0xa34164904390a0514051)) = box22706_9_gram35_run0 := by decide +kernel

theorem box22706_9_gram35_run : box22706_9_gram33_right.bind (run row22706Orientation.signs 5 0xa34164904390a0514051) = box22706_9_gram35_run0 :=
  box22706_9_gram35_run0_eq

def box22706_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram35_run0 0 0 4 5 (139357653408281) false).map Grid.toRows)
def box22706_9_gram35_left : Option (Grid 12) := box22706_9_gram35_leftRows.map Grid.ofRows
theorem box22706_9_gram35_left_eq : splitChild? row22706Orientation.signs box22706_9_gram35_run0 0 0 4 5 (139357653408281) false = box22706_9_gram35_left := by decide +kernel

def box22706_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_9_gram35_run0 0 0 4 5 (139357653408281) true).map Grid.toRows)
def box22706_9_gram35_right : Option (Grid 12) := box22706_9_gram35_rightRows.map Grid.ofRows
theorem box22706_9_gram35_right_eq : splitChild? row22706Orientation.signs box22706_9_gram35_run0 0 0 4 5 (139357653408281) true = box22706_9_gram35_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
