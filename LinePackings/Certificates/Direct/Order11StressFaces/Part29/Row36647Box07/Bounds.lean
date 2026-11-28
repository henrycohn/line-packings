module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
def box36647_7_start : Option (Grid 11) := box36647_7_startRows.map Grid.ofRows
theorem box36647_7_start_eq : (some (angleStart row36647Pattern row36647Cuts (197226789392319, 197656654458315))) = box36647_7_start := by decide +kernel

def box36647_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_7_gram0_run0 : Option (Grid 11) := box36647_7_gram0_run0Rows.map Grid.ofRows
theorem box36647_7_gram0_run0_eq : (box36647_7_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_7_gram0_run0 := by decide +kernel

theorem box36647_7_gram0_run : box36647_7_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_7_gram0_run0 :=
  box36647_7_gram0_run0_eq

def box36647_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram0_run0 0 0 4 5 (96285739566504) false).map Grid.toRows)
def box36647_7_gram0_left : Option (Grid 11) := box36647_7_gram0_leftRows.map Grid.ofRows
theorem box36647_7_gram0_left_eq : splitChild? row36647Orientation.signs box36647_7_gram0_run0 0 0 4 5 (96285739566504) false = box36647_7_gram0_left := by decide +kernel

def box36647_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram0_run0 0 0 4 5 (96285739566504) true).map Grid.toRows)
def box36647_7_gram0_right : Option (Grid 11) := box36647_7_gram0_rightRows.map Grid.ofRows
theorem box36647_7_gram0_right_eq : splitChild? row36647Orientation.signs box36647_7_gram0_run0 0 0 4 5 (96285739566504) true = box36647_7_gram0_right := by decide +kernel

def box36647_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_7_gram1_run0 : Option (Grid 11) := box36647_7_gram1_run0Rows.map Grid.ofRows
theorem box36647_7_gram1_run0_eq : (box36647_7_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram1_run0 := by decide +kernel

theorem box36647_7_gram1_run : box36647_7_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram1_run0 :=
  box36647_7_gram1_run0_eq

def box36647_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_run0 0 0 4 6 (-96285739566505) false).map Grid.toRows)
def box36647_7_gram1_left : Option (Grid 11) := box36647_7_gram1_leftRows.map Grid.ofRows
theorem box36647_7_gram1_left_eq : splitChild? row36647Orientation.signs box36647_7_gram1_run0 0 0 4 6 (-96285739566505) false = box36647_7_gram1_left := by decide +kernel

def box36647_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_run0 0 0 4 6 (-96285739566505) true).map Grid.toRows)
def box36647_7_gram1_right : Option (Grid 11) := box36647_7_gram1_rightRows.map Grid.ofRows
theorem box36647_7_gram1_right_eq : splitChild? row36647Orientation.signs box36647_7_gram1_run0 0 0 4 6 (-96285739566505) true = box36647_7_gram1_right := by decide +kernel

theorem box36647_7_gram2_run : box36647_7_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram1_left

def box36647_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_left 0 0 5 6 (96285739566504) false).map Grid.toRows)
def box36647_7_gram2_left : Option (Grid 11) := box36647_7_gram2_leftRows.map Grid.ofRows
theorem box36647_7_gram2_left_eq : splitChild? row36647Orientation.signs box36647_7_gram1_left 0 0 5 6 (96285739566504) false = box36647_7_gram2_left := by decide +kernel

def box36647_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_left 0 0 5 6 (96285739566504) true).map Grid.toRows)
def box36647_7_gram2_right : Option (Grid 11) := box36647_7_gram2_rightRows.map Grid.ofRows
theorem box36647_7_gram2_right_eq : splitChild? row36647Orientation.signs box36647_7_gram1_left 0 0 5 6 (96285739566504) true = box36647_7_gram2_right := by decide +kernel

def box36647_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_7_gram3_run0 : Option (Grid 11) := box36647_7_gram3_run0Rows.map Grid.ofRows
theorem box36647_7_gram3_run0_eq : (box36647_7_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_7_gram3_run0 := by decide +kernel

theorem box36647_7_gram3_run : box36647_7_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_7_gram3_run0 :=
  box36647_7_gram3_run0_eq

def box36647_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_run0 0 0 4 5 (45600282120599) false).map Grid.toRows)
def box36647_7_gram3_left : Option (Grid 11) := box36647_7_gram3_leftRows.map Grid.ofRows
theorem box36647_7_gram3_left_eq : splitChild? row36647Orientation.signs box36647_7_gram3_run0 0 0 4 5 (45600282120599) false = box36647_7_gram3_left := by decide +kernel

def box36647_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_run0 0 0 4 5 (45600282120599) true).map Grid.toRows)
def box36647_7_gram3_right : Option (Grid 11) := box36647_7_gram3_rightRows.map Grid.ofRows
theorem box36647_7_gram3_right_eq : splitChild? row36647Orientation.signs box36647_7_gram3_run0 0 0 4 5 (45600282120599) true = box36647_7_gram3_right := by decide +kernel

theorem box36647_7_gram4_run : box36647_7_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram3_left

def box36647_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_left 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram4_left : Option (Grid 11) := box36647_7_gram4_leftRows.map Grid.ofRows
theorem box36647_7_gram4_left_eq : splitChild? row36647Orientation.signs box36647_7_gram3_left 0 0 4 6 (-146971197012410) false = box36647_7_gram4_left := by decide +kernel

def box36647_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_left 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram4_right : Option (Grid 11) := box36647_7_gram4_rightRows.map Grid.ofRows
theorem box36647_7_gram4_right_eq : splitChild? row36647Orientation.signs box36647_7_gram3_left 0 0 4 6 (-146971197012410) true = box36647_7_gram4_right := by decide +kernel

def box36647_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
def box36647_7_gram5_run0 : Option (Grid 11) := box36647_7_gram5_run0Rows.map Grid.ofRows
theorem box36647_7_gram5_run0_eq : (box36647_7_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_7_gram5_run0 := by decide +kernel

theorem box36647_7_gram5_run : box36647_7_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_7_gram5_run0 :=
  box36647_7_gram5_run0_eq

def box36647_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram5_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
def box36647_7_gram5_left : Option (Grid 11) := box36647_7_gram5_leftRows.map Grid.ofRows
theorem box36647_7_gram5_left_eq : splitChild? row36647Orientation.signs box36647_7_gram5_run0 0 0 5 6 (45600282120599) false = box36647_7_gram5_left := by decide +kernel

def box36647_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram5_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
def box36647_7_gram5_right : Option (Grid 11) := box36647_7_gram5_rightRows.map Grid.ofRows
theorem box36647_7_gram5_right_eq : splitChild? row36647Orientation.signs box36647_7_gram5_run0 0 0 5 6 (45600282120599) true = box36647_7_gram5_right := by decide +kernel

theorem box36647_7_gram15_run : box36647_7_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram5_right

def box36647_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram5_right 0 0 4 5 (20257553397646) false).map Grid.toRows)
def box36647_7_gram15_left : Option (Grid 11) := box36647_7_gram15_leftRows.map Grid.ofRows
theorem box36647_7_gram15_left_eq : splitChild? row36647Orientation.signs box36647_7_gram5_right 0 0 4 5 (20257553397646) false = box36647_7_gram15_left := by decide +kernel

def box36647_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram5_right 0 0 4 5 (20257553397646) true).map Grid.toRows)
def box36647_7_gram15_right : Option (Grid 11) := box36647_7_gram15_rightRows.map Grid.ofRows
theorem box36647_7_gram15_right_eq : splitChild? row36647Orientation.signs box36647_7_gram5_right 0 0 4 5 (20257553397646) true = box36647_7_gram15_right := by decide +kernel

theorem box36647_7_gram67_run : box36647_7_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram3_right

def box36647_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_right 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram67_left : Option (Grid 11) := box36647_7_gram67_leftRows.map Grid.ofRows
theorem box36647_7_gram67_left_eq : splitChild? row36647Orientation.signs box36647_7_gram3_right 0 0 4 6 (-146971197012410) false = box36647_7_gram67_left := by decide +kernel

def box36647_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram3_right 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram67_right : Option (Grid 11) := box36647_7_gram67_rightRows.map Grid.ofRows
theorem box36647_7_gram67_right_eq : splitChild? row36647Orientation.signs box36647_7_gram3_right 0 0 4 6 (-146971197012410) true = box36647_7_gram67_right := by decide +kernel

def box36647_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram67_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_7_gram68_run0 : Option (Grid 11) := box36647_7_gram68_run0Rows.map Grid.ofRows
theorem box36647_7_gram68_run0_eq : (box36647_7_gram67_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_7_gram68_run0 := by decide +kernel

theorem box36647_7_gram68_run : box36647_7_gram67_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_7_gram68_run0 :=
  box36647_7_gram68_run0_eq

def box36647_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram68_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
def box36647_7_gram68_left : Option (Grid 11) := box36647_7_gram68_leftRows.map Grid.ofRows
theorem box36647_7_gram68_left_eq : splitChild? row36647Orientation.signs box36647_7_gram68_run0 0 0 5 6 (45600282120599) false = box36647_7_gram68_left := by decide +kernel

def box36647_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram68_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
def box36647_7_gram68_right : Option (Grid 11) := box36647_7_gram68_rightRows.map Grid.ofRows
theorem box36647_7_gram68_right_eq : splitChild? row36647Orientation.signs box36647_7_gram68_run0 0 0 5 6 (45600282120599) true = box36647_7_gram68_right := by decide +kernel

theorem box36647_7_gram78_run : box36647_7_gram68_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram68_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram68_right

def box36647_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram68_right 0 0 4 5 (70943010843551) false).map Grid.toRows)
def box36647_7_gram78_left : Option (Grid 11) := box36647_7_gram78_leftRows.map Grid.ofRows
theorem box36647_7_gram78_left_eq : splitChild? row36647Orientation.signs box36647_7_gram68_right 0 0 4 5 (70943010843551) false = box36647_7_gram78_left := by decide +kernel

def box36647_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram68_right 0 0 4 5 (70943010843551) true).map Grid.toRows)
def box36647_7_gram78_right : Option (Grid 11) := box36647_7_gram78_rightRows.map Grid.ofRows
theorem box36647_7_gram78_right_eq : splitChild? row36647Orientation.signs box36647_7_gram68_right 0 0 4 5 (70943010843551) true = box36647_7_gram78_right := by decide +kernel

theorem box36647_7_gram124_run : box36647_7_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram2_right

def box36647_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram2_right 0 0 5 6 (146971197012409) false).map Grid.toRows)
def box36647_7_gram124_left : Option (Grid 11) := box36647_7_gram124_leftRows.map Grid.ofRows
theorem box36647_7_gram124_left_eq : splitChild? row36647Orientation.signs box36647_7_gram2_right 0 0 5 6 (146971197012409) false = box36647_7_gram124_left := by decide +kernel

def box36647_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram2_right 0 0 5 6 (146971197012409) true).map Grid.toRows)
def box36647_7_gram124_right : Option (Grid 11) := box36647_7_gram124_rightRows.map Grid.ofRows
theorem box36647_7_gram124_right_eq : splitChild? row36647Orientation.signs box36647_7_gram2_right 0 0 5 6 (146971197012409) true = box36647_7_gram124_right := by decide +kernel

def box36647_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram124_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_7_gram125_run0 : Option (Grid 11) := box36647_7_gram125_run0Rows.map Grid.ofRows
theorem box36647_7_gram125_run0_eq : (box36647_7_gram124_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_7_gram125_run0 := by decide +kernel

theorem box36647_7_gram125_run : box36647_7_gram124_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_7_gram125_run0 :=
  box36647_7_gram125_run0_eq

def box36647_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram125_run0 0 0 4 5 (45600282120599) false).map Grid.toRows)
def box36647_7_gram125_left : Option (Grid 11) := box36647_7_gram125_leftRows.map Grid.ofRows
theorem box36647_7_gram125_left_eq : splitChild? row36647Orientation.signs box36647_7_gram125_run0 0 0 4 5 (45600282120599) false = box36647_7_gram125_left := by decide +kernel

def box36647_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram125_run0 0 0 4 5 (45600282120599) true).map Grid.toRows)
def box36647_7_gram125_right : Option (Grid 11) := box36647_7_gram125_rightRows.map Grid.ofRows
theorem box36647_7_gram125_right_eq : splitChild? row36647Orientation.signs box36647_7_gram125_run0 0 0 4 5 (45600282120599) true = box36647_7_gram125_right := by decide +kernel

def box36647_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram125_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_7_gram126_run0 : Option (Grid 11) := box36647_7_gram126_run0Rows.map Grid.ofRows
theorem box36647_7_gram126_run0_eq : (box36647_7_gram125_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_7_gram126_run0 := by decide +kernel

theorem box36647_7_gram126_run : box36647_7_gram125_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_7_gram126_run0 :=
  box36647_7_gram126_run0_eq

def box36647_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram126_run0 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram126_left : Option (Grid 11) := box36647_7_gram126_leftRows.map Grid.ofRows
theorem box36647_7_gram126_left_eq : splitChild? row36647Orientation.signs box36647_7_gram126_run0 0 0 4 6 (-146971197012410) false = box36647_7_gram126_left := by decide +kernel

def box36647_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram126_run0 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram126_right : Option (Grid 11) := box36647_7_gram126_rightRows.map Grid.ofRows
theorem box36647_7_gram126_right_eq : splitChild? row36647Orientation.signs box36647_7_gram126_run0 0 0 4 6 (-146971197012410) true = box36647_7_gram126_right := by decide +kernel

def box36647_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram126_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_7_gram127_run0 : Option (Grid 11) := box36647_7_gram127_run0Rows.map Grid.ofRows
theorem box36647_7_gram127_run0_eq : (box36647_7_gram126_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_7_gram127_run0 := by decide +kernel

theorem box36647_7_gram127_run : box36647_7_gram126_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_7_gram127_run0 :=
  box36647_7_gram127_run0_eq

def box36647_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram127_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
def box36647_7_gram127_left : Option (Grid 11) := box36647_7_gram127_leftRows.map Grid.ofRows
theorem box36647_7_gram127_left_eq : splitChild? row36647Orientation.signs box36647_7_gram127_run0 0 0 4 5 (20257553397646) false = box36647_7_gram127_left := by decide +kernel

def box36647_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram127_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
def box36647_7_gram127_right : Option (Grid 11) := box36647_7_gram127_rightRows.map Grid.ofRows
theorem box36647_7_gram127_right_eq : splitChild? row36647Orientation.signs box36647_7_gram127_run0 0 0 4 5 (20257553397646) true = box36647_7_gram127_right := by decide +kernel

theorem box36647_7_gram189_run : box36647_7_gram125_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram125_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram125_right

def box36647_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram125_right 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram189_left : Option (Grid 11) := box36647_7_gram189_leftRows.map Grid.ofRows
theorem box36647_7_gram189_left_eq : splitChild? row36647Orientation.signs box36647_7_gram125_right 0 0 4 6 (-146971197012410) false = box36647_7_gram189_left := by decide +kernel

def box36647_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram125_right 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram189_right : Option (Grid 11) := box36647_7_gram189_rightRows.map Grid.ofRows
theorem box36647_7_gram189_right_eq : splitChild? row36647Orientation.signs box36647_7_gram125_right 0 0 4 6 (-146971197012410) true = box36647_7_gram189_right := by decide +kernel

def box36647_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram189_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_7_gram190_run0 : Option (Grid 11) := box36647_7_gram190_run0Rows.map Grid.ofRows
theorem box36647_7_gram190_run0_eq : (box36647_7_gram189_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_7_gram190_run0 := by decide +kernel

theorem box36647_7_gram190_run : box36647_7_gram189_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_7_gram190_run0 :=
  box36647_7_gram190_run0_eq

def box36647_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_run0 0 0 4 5 (70943010843551) false).map Grid.toRows)
def box36647_7_gram190_left : Option (Grid 11) := box36647_7_gram190_leftRows.map Grid.ofRows
theorem box36647_7_gram190_left_eq : splitChild? row36647Orientation.signs box36647_7_gram190_run0 0 0 4 5 (70943010843551) false = box36647_7_gram190_left := by decide +kernel

def box36647_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_run0 0 0 4 5 (70943010843551) true).map Grid.toRows)
def box36647_7_gram190_right : Option (Grid 11) := box36647_7_gram190_rightRows.map Grid.ofRows
theorem box36647_7_gram190_right_eq : splitChild? row36647Orientation.signs box36647_7_gram190_run0 0 0 4 5 (70943010843551) true = box36647_7_gram190_right := by decide +kernel

def box36647_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram124_right.bind (run row36647Orientation.signs 4 0x95a6927650627652))).map Grid.toRows)
def box36647_7_gram250_run0 : Option (Grid 11) := box36647_7_gram250_run0Rows.map Grid.ofRows
theorem box36647_7_gram250_run0_eq : (box36647_7_gram124_right.bind (run row36647Orientation.signs 4 0x95a6927650627652)) = box36647_7_gram250_run0 := by decide +kernel

theorem box36647_7_gram250_run : box36647_7_gram124_right.bind (run row36647Orientation.signs 4 0x95a6927650627652) = box36647_7_gram250_run0 :=
  box36647_7_gram250_run0_eq

def box36647_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_run0 0 0 4 5 (45600282120599) false).map Grid.toRows)
def box36647_7_gram250_left : Option (Grid 11) := box36647_7_gram250_leftRows.map Grid.ofRows
theorem box36647_7_gram250_left_eq : splitChild? row36647Orientation.signs box36647_7_gram250_run0 0 0 4 5 (45600282120599) false = box36647_7_gram250_left := by decide +kernel

def box36647_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_run0 0 0 4 5 (45600282120599) true).map Grid.toRows)
def box36647_7_gram250_right : Option (Grid 11) := box36647_7_gram250_rightRows.map Grid.ofRows
theorem box36647_7_gram250_right_eq : splitChild? row36647Orientation.signs box36647_7_gram250_run0 0 0 4 5 (45600282120599) true = box36647_7_gram250_right := by decide +kernel

theorem box36647_7_gram251_run : box36647_7_gram250_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram250_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram250_left

def box36647_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_left 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram251_left : Option (Grid 11) := box36647_7_gram251_leftRows.map Grid.ofRows
theorem box36647_7_gram251_left_eq : splitChild? row36647Orientation.signs box36647_7_gram250_left 0 0 4 6 (-146971197012410) false = box36647_7_gram251_left := by decide +kernel

def box36647_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram250_left 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram251_right : Option (Grid 11) := box36647_7_gram251_rightRows.map Grid.ofRows
theorem box36647_7_gram251_right_eq : splitChild? row36647Orientation.signs box36647_7_gram250_left 0 0 4 6 (-146971197012410) true = box36647_7_gram251_right := by decide +kernel

def box36647_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram251_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_7_gram252_run0 : Option (Grid 11) := box36647_7_gram252_run0Rows.map Grid.ofRows
theorem box36647_7_gram252_run0_eq : (box36647_7_gram251_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_7_gram252_run0 := by decide +kernel

theorem box36647_7_gram252_run : box36647_7_gram251_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_7_gram252_run0 :=
  box36647_7_gram252_run0_eq

def box36647_7_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram252_run0 0 0 5 6 (172313925735362) false).map Grid.toRows)
def box36647_7_gram252_left : Option (Grid 11) := box36647_7_gram252_leftRows.map Grid.ofRows
theorem box36647_7_gram252_left_eq : splitChild? row36647Orientation.signs box36647_7_gram252_run0 0 0 5 6 (172313925735362) false = box36647_7_gram252_left := by decide +kernel

def box36647_7_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram252_run0 0 0 5 6 (172313925735362) true).map Grid.toRows)
def box36647_7_gram252_right : Option (Grid 11) := box36647_7_gram252_rightRows.map Grid.ofRows
theorem box36647_7_gram252_right_eq : splitChild? row36647Orientation.signs box36647_7_gram252_run0 0 0 5 6 (172313925735362) true = box36647_7_gram252_right := by decide +kernel

def box36647_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram252_left.bind (run row36647Orientation.signs 4 0x21a5a26550626052))).map Grid.toRows)
def box36647_7_gram253_run0 : Option (Grid 11) := box36647_7_gram253_run0Rows.map Grid.ofRows
theorem box36647_7_gram253_run0_eq : (box36647_7_gram252_left.bind (run row36647Orientation.signs 4 0x21a5a26550626052)) = box36647_7_gram253_run0 := by decide +kernel

theorem box36647_7_gram253_run : box36647_7_gram252_left.bind (run row36647Orientation.signs 4 0x21a5a26550626052) = box36647_7_gram253_run0 :=
  box36647_7_gram253_run0_eq

def box36647_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram253_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
def box36647_7_gram253_left : Option (Grid 11) := box36647_7_gram253_leftRows.map Grid.ofRows
theorem box36647_7_gram253_left_eq : splitChild? row36647Orientation.signs box36647_7_gram253_run0 0 0 4 5 (20257553397646) false = box36647_7_gram253_left := by decide +kernel

def box36647_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram253_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
def box36647_7_gram253_right : Option (Grid 11) := box36647_7_gram253_rightRows.map Grid.ofRows
theorem box36647_7_gram253_right_eq : splitChild? row36647Orientation.signs box36647_7_gram253_run0 0 0 4 5 (20257553397646) true = box36647_7_gram253_right := by decide +kernel

def box36647_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041))).map Grid.toRows)
def box36647_7_gram412_run0 : Option (Grid 11) := box36647_7_gram412_run0Rows.map Grid.ofRows
theorem box36647_7_gram412_run0_eq : (box36647_7_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041)) = box36647_7_gram412_run0 := by decide +kernel

theorem box36647_7_gram412_run : box36647_7_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041) = box36647_7_gram412_run0 :=
  box36647_7_gram412_run0_eq

def box36647_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_run0 0 0 4 6 (-96285739566505) false).map Grid.toRows)
def box36647_7_gram412_left : Option (Grid 11) := box36647_7_gram412_leftRows.map Grid.ofRows
theorem box36647_7_gram412_left_eq : splitChild? row36647Orientation.signs box36647_7_gram412_run0 0 0 4 6 (-96285739566505) false = box36647_7_gram412_left := by decide +kernel

def box36647_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_run0 0 0 4 6 (-96285739566505) true).map Grid.toRows)
def box36647_7_gram412_right : Option (Grid 11) := box36647_7_gram412_rightRows.map Grid.ofRows
theorem box36647_7_gram412_right_eq : splitChild? row36647Orientation.signs box36647_7_gram412_run0 0 0 4 6 (-96285739566505) true = box36647_7_gram412_right := by decide +kernel

theorem box36647_7_gram413_run : box36647_7_gram412_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram412_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram412_left

def box36647_7_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_left 0 0 5 6 (96285739566504) false).map Grid.toRows)
def box36647_7_gram413_left : Option (Grid 11) := box36647_7_gram413_leftRows.map Grid.ofRows
theorem box36647_7_gram413_left_eq : splitChild? row36647Orientation.signs box36647_7_gram412_left 0 0 5 6 (96285739566504) false = box36647_7_gram413_left := by decide +kernel

def box36647_7_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_left 0 0 5 6 (96285739566504) true).map Grid.toRows)
def box36647_7_gram413_right : Option (Grid 11) := box36647_7_gram413_rightRows.map Grid.ofRows
theorem box36647_7_gram413_right_eq : splitChild? row36647Orientation.signs box36647_7_gram412_left 0 0 5 6 (96285739566504) true = box36647_7_gram413_right := by decide +kernel

def box36647_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram413_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_7_gram414_run0 : Option (Grid 11) := box36647_7_gram414_run0Rows.map Grid.ofRows
theorem box36647_7_gram414_run0_eq : (box36647_7_gram413_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_7_gram414_run0 := by decide +kernel

theorem box36647_7_gram414_run : box36647_7_gram413_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_7_gram414_run0 :=
  box36647_7_gram414_run0_eq

def box36647_7_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram414_run0 0 0 4 5 (146971197012409) false).map Grid.toRows)
def box36647_7_gram414_left : Option (Grid 11) := box36647_7_gram414_leftRows.map Grid.ofRows
theorem box36647_7_gram414_left_eq : splitChild? row36647Orientation.signs box36647_7_gram414_run0 0 0 4 5 (146971197012409) false = box36647_7_gram414_left := by decide +kernel

def box36647_7_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram414_run0 0 0 4 5 (146971197012409) true).map Grid.toRows)
def box36647_7_gram414_right : Option (Grid 11) := box36647_7_gram414_rightRows.map Grid.ofRows
theorem box36647_7_gram414_right_eq : splitChild? row36647Orientation.signs box36647_7_gram414_run0 0 0 4 5 (146971197012409) true = box36647_7_gram414_right := by decide +kernel

def box36647_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram414_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_7_gram415_run0 : Option (Grid 11) := box36647_7_gram415_run0Rows.map Grid.ofRows
theorem box36647_7_gram415_run0_eq : (box36647_7_gram414_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_7_gram415_run0 := by decide +kernel

theorem box36647_7_gram415_run : box36647_7_gram414_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_7_gram415_run0 :=
  box36647_7_gram415_run0_eq

def box36647_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram415_run0 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram415_left : Option (Grid 11) := box36647_7_gram415_leftRows.map Grid.ofRows
theorem box36647_7_gram415_left_eq : splitChild? row36647Orientation.signs box36647_7_gram415_run0 0 0 4 6 (-146971197012410) false = box36647_7_gram415_left := by decide +kernel

def box36647_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram415_run0 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram415_right : Option (Grid 11) := box36647_7_gram415_rightRows.map Grid.ofRows
theorem box36647_7_gram415_right_eq : splitChild? row36647Orientation.signs box36647_7_gram415_run0 0 0 4 6 (-146971197012410) true = box36647_7_gram415_right := by decide +kernel

def box36647_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram415_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_7_gram416_run0 : Option (Grid 11) := box36647_7_gram416_run0Rows.map Grid.ofRows
theorem box36647_7_gram416_run0_eq : (box36647_7_gram415_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_7_gram416_run0 := by decide +kernel

theorem box36647_7_gram416_run : box36647_7_gram415_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_7_gram416_run0 :=
  box36647_7_gram416_run0_eq

def box36647_7_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram416_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
def box36647_7_gram416_left : Option (Grid 11) := box36647_7_gram416_leftRows.map Grid.ofRows
theorem box36647_7_gram416_left_eq : splitChild? row36647Orientation.signs box36647_7_gram416_run0 0 0 5 6 (45600282120599) false = box36647_7_gram416_left := by decide +kernel

def box36647_7_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram416_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
def box36647_7_gram416_right : Option (Grid 11) := box36647_7_gram416_rightRows.map Grid.ofRows
theorem box36647_7_gram416_right_eq : splitChild? row36647Orientation.signs box36647_7_gram416_run0 0 0 5 6 (45600282120599) true = box36647_7_gram416_right := by decide +kernel

def box36647_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram416_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_7_gram424_run0 : Option (Grid 11) := box36647_7_gram424_run0Rows.map Grid.ofRows
theorem box36647_7_gram424_run0_eq : (box36647_7_gram416_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_7_gram424_run0 := by decide +kernel

theorem box36647_7_gram424_run : box36647_7_gram416_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_7_gram424_run0 :=
  box36647_7_gram424_run0_eq

def box36647_7_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram424_run0 0 0 4 5 (121628468289456) false).map Grid.toRows)
def box36647_7_gram424_left : Option (Grid 11) := box36647_7_gram424_leftRows.map Grid.ofRows
theorem box36647_7_gram424_left_eq : splitChild? row36647Orientation.signs box36647_7_gram424_run0 0 0 4 5 (121628468289456) false = box36647_7_gram424_left := by decide +kernel

def box36647_7_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram424_run0 0 0 4 5 (121628468289456) true).map Grid.toRows)
def box36647_7_gram424_right : Option (Grid 11) := box36647_7_gram424_rightRows.map Grid.ofRows
theorem box36647_7_gram424_right_eq : splitChild? row36647Orientation.signs box36647_7_gram424_run0 0 0 4 5 (121628468289456) true = box36647_7_gram424_right := by decide +kernel

def box36647_7_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram414_right.bind (run row36647Orientation.signs 8 0x405150412150915471544051954150419154a451745140519541))).map Grid.toRows)
def box36647_7_gram482_run0 : Option (Grid 11) := box36647_7_gram482_run0Rows.map Grid.ofRows
theorem box36647_7_gram482_run0_eq : (box36647_7_gram414_right.bind (run row36647Orientation.signs 8 0x405150412150915471544051954150419154a451745140519541)) = box36647_7_gram482_run0 := by decide +kernel

def box36647_7_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram482_run0.bind (run row36647Orientation.signs 5 0x40515041215091547154))).map Grid.toRows)
def box36647_7_gram482_run8 : Option (Grid 11) := box36647_7_gram482_run8Rows.map Grid.ofRows
theorem box36647_7_gram482_run8_eq : (box36647_7_gram482_run0.bind (run row36647Orientation.signs 5 0x40515041215091547154)) = box36647_7_gram482_run8 := by decide +kernel

theorem box36647_7_gram482_run : box36647_7_gram414_right.bind (run row36647Orientation.signs 13 0x405150412150915471544051954150419154a451745140519541) = box36647_7_gram482_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x405150412150915471544051954150419154a451745140519541 box36647_7_gram482_run0_eq (box36647_7_gram482_run8_eq)

def box36647_7_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram482_run8 0 0 4 6 (-146971197012410) false).map Grid.toRows)
def box36647_7_gram482_left : Option (Grid 11) := box36647_7_gram482_leftRows.map Grid.ofRows
theorem box36647_7_gram482_left_eq : splitChild? row36647Orientation.signs box36647_7_gram482_run8 0 0 4 6 (-146971197012410) false = box36647_7_gram482_left := by decide +kernel

def box36647_7_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram482_run8 0 0 4 6 (-146971197012410) true).map Grid.toRows)
def box36647_7_gram482_right : Option (Grid 11) := box36647_7_gram482_rightRows.map Grid.ofRows
theorem box36647_7_gram482_right_eq : splitChild? row36647Orientation.signs box36647_7_gram482_run8 0 0 4 6 (-146971197012410) true = box36647_7_gram482_right := by decide +kernel

def box36647_7_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram413_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_7_gram513_run0 : Option (Grid 11) := box36647_7_gram513_run0Rows.map Grid.ofRows
theorem box36647_7_gram513_run0_eq : (box36647_7_gram413_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_7_gram513_run0 := by decide +kernel

theorem box36647_7_gram513_run : box36647_7_gram413_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_7_gram513_run0 :=
  box36647_7_gram513_run0_eq

def box36647_7_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram513_run0 0 0 4 5 (146971197012409) false).map Grid.toRows)
def box36647_7_gram513_left : Option (Grid 11) := box36647_7_gram513_leftRows.map Grid.ofRows
theorem box36647_7_gram513_left_eq : splitChild? row36647Orientation.signs box36647_7_gram513_run0 0 0 4 5 (146971197012409) false = box36647_7_gram513_left := by decide +kernel

def box36647_7_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram513_run0 0 0 4 5 (146971197012409) true).map Grid.toRows)
def box36647_7_gram513_right : Option (Grid 11) := box36647_7_gram513_rightRows.map Grid.ofRows
theorem box36647_7_gram513_right_eq : splitChild? row36647Orientation.signs box36647_7_gram513_run0 0 0 4 5 (146971197012409) true = box36647_7_gram513_right := by decide +kernel

theorem box36647_7_gram514_run : box36647_7_gram513_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram513_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram513_left

def box36647_7_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram513_left 0 0 5 6 (146971197012409) false).map Grid.toRows)
def box36647_7_gram514_left : Option (Grid 11) := box36647_7_gram514_leftRows.map Grid.ofRows
theorem box36647_7_gram514_left_eq : splitChild? row36647Orientation.signs box36647_7_gram513_left 0 0 5 6 (146971197012409) false = box36647_7_gram514_left := by decide +kernel

def box36647_7_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram513_left 0 0 5 6 (146971197012409) true).map Grid.toRows)
def box36647_7_gram514_right : Option (Grid 11) := box36647_7_gram514_rightRows.map Grid.ofRows
theorem box36647_7_gram514_right_eq : splitChild? row36647Orientation.signs box36647_7_gram513_left 0 0 5 6 (146971197012409) true = box36647_7_gram514_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
