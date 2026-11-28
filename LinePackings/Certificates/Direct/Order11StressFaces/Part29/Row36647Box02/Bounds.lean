module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
def box36647_2_start : Option (Grid 11) := box36647_2_startRows.map Grid.ofRows
theorem box36647_2_start_eq : (some (angleStart row36647Pattern row36647Cuts (195077464062342, 195507329128337))) = box36647_2_start := by decide +kernel

def box36647_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_2_gram0_run0 : Option (Grid 11) := box36647_2_gram0_run0Rows.map Grid.ofRows
theorem box36647_2_gram0_run0_eq : (box36647_2_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_2_gram0_run0 := by decide +kernel

theorem box36647_2_gram0_run : box36647_2_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_2_gram0_run0 :=
  box36647_2_gram0_run0_eq

def box36647_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram0_run0 0 0 4 5 (92215466141150) false).map Grid.toRows)
def box36647_2_gram0_left : Option (Grid 11) := box36647_2_gram0_leftRows.map Grid.ofRows
theorem box36647_2_gram0_left_eq : splitChild? row36647Orientation.signs box36647_2_gram0_run0 0 0 4 5 (92215466141150) false = box36647_2_gram0_left := by decide +kernel

def box36647_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram0_run0 0 0 4 5 (92215466141150) true).map Grid.toRows)
def box36647_2_gram0_right : Option (Grid 11) := box36647_2_gram0_rightRows.map Grid.ofRows
theorem box36647_2_gram0_right_eq : splitChild? row36647Orientation.signs box36647_2_gram0_run0 0 0 4 5 (92215466141150) true = box36647_2_gram0_right := by decide +kernel

def box36647_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_2_gram1_run0 : Option (Grid 11) := box36647_2_gram1_run0Rows.map Grid.ofRows
theorem box36647_2_gram1_run0_eq : (box36647_2_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram1_run0 := by decide +kernel

theorem box36647_2_gram1_run : box36647_2_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_2_gram1_run0 :=
  box36647_2_gram1_run0_eq

def box36647_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_run0 0 0 4 6 (-92215466141151) false).map Grid.toRows)
def box36647_2_gram1_left : Option (Grid 11) := box36647_2_gram1_leftRows.map Grid.ofRows
theorem box36647_2_gram1_left_eq : splitChild? row36647Orientation.signs box36647_2_gram1_run0 0 0 4 6 (-92215466141151) false = box36647_2_gram1_left := by decide +kernel

def box36647_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_run0 0 0 4 6 (-92215466141151) true).map Grid.toRows)
def box36647_2_gram1_right : Option (Grid 11) := box36647_2_gram1_rightRows.map Grid.ofRows
theorem box36647_2_gram1_right_eq : splitChild? row36647Orientation.signs box36647_2_gram1_run0 0 0 4 6 (-92215466141151) true = box36647_2_gram1_right := by decide +kernel

theorem box36647_2_gram2_run : box36647_2_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram1_left

def box36647_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_left 0 0 5 6 (92215466141150) false).map Grid.toRows)
def box36647_2_gram2_left : Option (Grid 11) := box36647_2_gram2_leftRows.map Grid.ofRows
theorem box36647_2_gram2_left_eq : splitChild? row36647Orientation.signs box36647_2_gram1_left 0 0 5 6 (92215466141150) false = box36647_2_gram2_left := by decide +kernel

def box36647_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_left 0 0 5 6 (92215466141150) true).map Grid.toRows)
def box36647_2_gram2_right : Option (Grid 11) := box36647_2_gram2_rightRows.map Grid.ofRows
theorem box36647_2_gram2_right_eq : splitChild? row36647Orientation.signs box36647_2_gram1_left 0 0 5 6 (92215466141150) true = box36647_2_gram2_right := by decide +kernel

def box36647_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_2_gram3_run0 : Option (Grid 11) := box36647_2_gram3_run0Rows.map Grid.ofRows
theorem box36647_2_gram3_run0_eq : (box36647_2_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_2_gram3_run0 := by decide +kernel

theorem box36647_2_gram3_run : box36647_2_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_2_gram3_run0 :=
  box36647_2_gram3_run0_eq

def box36647_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_run0 0 0 4 5 (40569534647557) false).map Grid.toRows)
def box36647_2_gram3_left : Option (Grid 11) := box36647_2_gram3_leftRows.map Grid.ofRows
theorem box36647_2_gram3_left_eq : splitChild? row36647Orientation.signs box36647_2_gram3_run0 0 0 4 5 (40569534647557) false = box36647_2_gram3_left := by decide +kernel

def box36647_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_run0 0 0 4 5 (40569534647557) true).map Grid.toRows)
def box36647_2_gram3_right : Option (Grid 11) := box36647_2_gram3_rightRows.map Grid.ofRows
theorem box36647_2_gram3_right_eq : splitChild? row36647Orientation.signs box36647_2_gram3_run0 0 0 4 5 (40569534647557) true = box36647_2_gram3_right := by decide +kernel

theorem box36647_2_gram64_run : box36647_2_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram2_right

def box36647_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram2_right 0 0 5 6 (143861397634743) false).map Grid.toRows)
def box36647_2_gram64_left : Option (Grid 11) := box36647_2_gram64_leftRows.map Grid.ofRows
theorem box36647_2_gram64_left_eq : splitChild? row36647Orientation.signs box36647_2_gram2_right 0 0 5 6 (143861397634743) false = box36647_2_gram64_left := by decide +kernel

def box36647_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram2_right 0 0 5 6 (143861397634743) true).map Grid.toRows)
def box36647_2_gram64_right : Option (Grid 11) := box36647_2_gram64_rightRows.map Grid.ofRows
theorem box36647_2_gram64_right_eq : splitChild? row36647Orientation.signs box36647_2_gram2_right 0 0 5 6 (143861397634743) true = box36647_2_gram64_right := by decide +kernel

def box36647_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram64_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_2_gram65_run0 : Option (Grid 11) := box36647_2_gram65_run0Rows.map Grid.ofRows
theorem box36647_2_gram65_run0_eq : (box36647_2_gram64_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_2_gram65_run0 := by decide +kernel

theorem box36647_2_gram65_run : box36647_2_gram64_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_2_gram65_run0 :=
  box36647_2_gram65_run0_eq

def box36647_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram65_run0 0 0 4 5 (40569534647557) false).map Grid.toRows)
def box36647_2_gram65_left : Option (Grid 11) := box36647_2_gram65_leftRows.map Grid.ofRows
theorem box36647_2_gram65_left_eq : splitChild? row36647Orientation.signs box36647_2_gram65_run0 0 0 4 5 (40569534647557) false = box36647_2_gram65_left := by decide +kernel

def box36647_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram65_run0 0 0 4 5 (40569534647557) true).map Grid.toRows)
def box36647_2_gram65_right : Option (Grid 11) := box36647_2_gram65_rightRows.map Grid.ofRows
theorem box36647_2_gram65_right_eq : splitChild? row36647Orientation.signs box36647_2_gram65_run0 0 0 4 5 (40569534647557) true = box36647_2_gram65_right := by decide +kernel

def box36647_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram64_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052))).map Grid.toRows)
def box36647_2_gram138_run0 : Option (Grid 11) := box36647_2_gram138_run0Rows.map Grid.ofRows
theorem box36647_2_gram138_run0_eq : (box36647_2_gram64_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052)) = box36647_2_gram138_run0 := by decide +kernel

theorem box36647_2_gram138_run : box36647_2_gram64_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052) = box36647_2_gram138_run0 :=
  box36647_2_gram138_run0_eq

def box36647_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram138_run0 0 0 4 5 (40569534647557) false).map Grid.toRows)
def box36647_2_gram138_left : Option (Grid 11) := box36647_2_gram138_leftRows.map Grid.ofRows
theorem box36647_2_gram138_left_eq : splitChild? row36647Orientation.signs box36647_2_gram138_run0 0 0 4 5 (40569534647557) false = box36647_2_gram138_left := by decide +kernel

def box36647_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram138_run0 0 0 4 5 (40569534647557) true).map Grid.toRows)
def box36647_2_gram138_right : Option (Grid 11) := box36647_2_gram138_rightRows.map Grid.ofRows
theorem box36647_2_gram138_right_eq : splitChild? row36647Orientation.signs box36647_2_gram138_run0 0 0 4 5 (40569534647557) true = box36647_2_gram138_right := by decide +kernel

def box36647_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram138_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_2_gram139_run0 : Option (Grid 11) := box36647_2_gram139_run0Rows.map Grid.ofRows
theorem box36647_2_gram139_run0_eq : (box36647_2_gram138_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_2_gram139_run0 := by decide +kernel

theorem box36647_2_gram139_run : box36647_2_gram138_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_2_gram139_run0 :=
  box36647_2_gram139_run0_eq

def box36647_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram139_run0 0 0 4 6 (-143861397634744) false).map Grid.toRows)
def box36647_2_gram139_left : Option (Grid 11) := box36647_2_gram139_leftRows.map Grid.ofRows
theorem box36647_2_gram139_left_eq : splitChild? row36647Orientation.signs box36647_2_gram139_run0 0 0 4 6 (-143861397634744) false = box36647_2_gram139_left := by decide +kernel

def box36647_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram139_run0 0 0 4 6 (-143861397634744) true).map Grid.toRows)
def box36647_2_gram139_right : Option (Grid 11) := box36647_2_gram139_rightRows.map Grid.ofRows
theorem box36647_2_gram139_right_eq : splitChild? row36647Orientation.signs box36647_2_gram139_run0 0 0 4 6 (-143861397634744) true = box36647_2_gram139_right := by decide +kernel

def box36647_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram139_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_2_gram140_run0 : Option (Grid 11) := box36647_2_gram140_run0Rows.map Grid.ofRows
theorem box36647_2_gram140_run0_eq : (box36647_2_gram139_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_2_gram140_run0 := by decide +kernel

theorem box36647_2_gram140_run : box36647_2_gram139_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_2_gram140_run0 :=
  box36647_2_gram140_run0_eq

def box36647_2_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram140_run0 0 0 5 6 (169684363381540) false).map Grid.toRows)
def box36647_2_gram140_left : Option (Grid 11) := box36647_2_gram140_leftRows.map Grid.ofRows
theorem box36647_2_gram140_left_eq : splitChild? row36647Orientation.signs box36647_2_gram140_run0 0 0 5 6 (169684363381540) false = box36647_2_gram140_left := by decide +kernel

def box36647_2_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram140_run0 0 0 5 6 (169684363381540) true).map Grid.toRows)
def box36647_2_gram140_right : Option (Grid 11) := box36647_2_gram140_rightRows.map Grid.ofRows
theorem box36647_2_gram140_right_eq : splitChild? row36647Orientation.signs box36647_2_gram140_run0 0 0 5 6 (169684363381540) true = box36647_2_gram140_right := by decide +kernel

def box36647_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_2_gram254_run0 : Option (Grid 11) := box36647_2_gram254_run0Rows.map Grid.ofRows
theorem box36647_2_gram254_run0_eq : (box36647_2_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_2_gram254_run0 := by decide +kernel

theorem box36647_2_gram254_run : box36647_2_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_2_gram254_run0 :=
  box36647_2_gram254_run0_eq

def box36647_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_run0 0 0 4 6 (-92215466141151) false).map Grid.toRows)
def box36647_2_gram254_left : Option (Grid 11) := box36647_2_gram254_leftRows.map Grid.ofRows
theorem box36647_2_gram254_left_eq : splitChild? row36647Orientation.signs box36647_2_gram254_run0 0 0 4 6 (-92215466141151) false = box36647_2_gram254_left := by decide +kernel

def box36647_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_run0 0 0 4 6 (-92215466141151) true).map Grid.toRows)
def box36647_2_gram254_right : Option (Grid 11) := box36647_2_gram254_rightRows.map Grid.ofRows
theorem box36647_2_gram254_right_eq : splitChild? row36647Orientation.signs box36647_2_gram254_run0 0 0 4 6 (-92215466141151) true = box36647_2_gram254_right := by decide +kernel

theorem box36647_2_gram255_run : box36647_2_gram254_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram254_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram254_left

def box36647_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_left 0 0 5 6 (92215466141150) false).map Grid.toRows)
def box36647_2_gram255_left : Option (Grid 11) := box36647_2_gram255_leftRows.map Grid.ofRows
theorem box36647_2_gram255_left_eq : splitChild? row36647Orientation.signs box36647_2_gram254_left 0 0 5 6 (92215466141150) false = box36647_2_gram255_left := by decide +kernel

def box36647_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_left 0 0 5 6 (92215466141150) true).map Grid.toRows)
def box36647_2_gram255_right : Option (Grid 11) := box36647_2_gram255_rightRows.map Grid.ofRows
theorem box36647_2_gram255_right_eq : splitChild? row36647Orientation.signs box36647_2_gram254_left 0 0 5 6 (92215466141150) true = box36647_2_gram255_right := by decide +kernel

def box36647_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram255_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_2_gram256_run0 : Option (Grid 11) := box36647_2_gram256_run0Rows.map Grid.ofRows
theorem box36647_2_gram256_run0_eq : (box36647_2_gram255_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_2_gram256_run0 := by decide +kernel

theorem box36647_2_gram256_run : box36647_2_gram255_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_2_gram256_run0 :=
  box36647_2_gram256_run0_eq

def box36647_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram256_run0 0 0 4 5 (143861397634743) false).map Grid.toRows)
def box36647_2_gram256_left : Option (Grid 11) := box36647_2_gram256_leftRows.map Grid.ofRows
theorem box36647_2_gram256_left_eq : splitChild? row36647Orientation.signs box36647_2_gram256_run0 0 0 4 5 (143861397634743) false = box36647_2_gram256_left := by decide +kernel

def box36647_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram256_run0 0 0 4 5 (143861397634743) true).map Grid.toRows)
def box36647_2_gram256_right : Option (Grid 11) := box36647_2_gram256_rightRows.map Grid.ofRows
theorem box36647_2_gram256_right_eq : splitChild? row36647Orientation.signs box36647_2_gram256_run0 0 0 4 5 (143861397634743) true = box36647_2_gram256_right := by decide +kernel

theorem box36647_2_gram317_run : box36647_2_gram255_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram255_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram255_right

def box36647_2_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram255_right 0 0 4 5 (143861397634743) false).map Grid.toRows)
def box36647_2_gram317_left : Option (Grid 11) := box36647_2_gram317_leftRows.map Grid.ofRows
theorem box36647_2_gram317_left_eq : splitChild? row36647Orientation.signs box36647_2_gram255_right 0 0 4 5 (143861397634743) false = box36647_2_gram317_left := by decide +kernel

def box36647_2_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram255_right 0 0 4 5 (143861397634743) true).map Grid.toRows)
def box36647_2_gram317_right : Option (Grid 11) := box36647_2_gram317_rightRows.map Grid.ofRows
theorem box36647_2_gram317_right_eq : splitChild? row36647Orientation.signs box36647_2_gram255_right 0 0 4 5 (143861397634743) true = box36647_2_gram317_right := by decide +kernel

theorem box36647_2_gram318_run : box36647_2_gram317_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram317_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram317_left

def box36647_2_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram317_left 0 0 5 6 (143861397634743) false).map Grid.toRows)
def box36647_2_gram318_left : Option (Grid 11) := box36647_2_gram318_leftRows.map Grid.ofRows
theorem box36647_2_gram318_left_eq : splitChild? row36647Orientation.signs box36647_2_gram317_left 0 0 5 6 (143861397634743) false = box36647_2_gram318_left := by decide +kernel

def box36647_2_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram317_left 0 0 5 6 (143861397634743) true).map Grid.toRows)
def box36647_2_gram318_right : Option (Grid 11) := box36647_2_gram318_rightRows.map Grid.ofRows
theorem box36647_2_gram318_right_eq : splitChild? row36647Orientation.signs box36647_2_gram317_left 0 0 5 6 (143861397634743) true = box36647_2_gram318_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
