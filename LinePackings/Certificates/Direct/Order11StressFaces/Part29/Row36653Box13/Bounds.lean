module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
def box36653_13_start : Option (Grid 11) := box36653_13_startRows.map Grid.ofRows
theorem box36653_13_start_eq : (some (angleStart row36653Pattern row36653Cuts (199805979788291, 200235844854287))) = box36653_13_start := by decide +kernel

def box36653_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_start.bind (run row36653Orientation.signs 3 0x603254a13260))).map Grid.toRows)
def box36653_13_gram0_run0 : Option (Grid 11) := box36653_13_gram0_run0Rows.map Grid.ofRows
theorem box36653_13_gram0_run0_eq : (box36653_13_start.bind (run row36653Orientation.signs 3 0x603254a13260)) = box36653_13_gram0_run0 := by decide +kernel

theorem box36653_13_gram0_run : box36653_13_start.bind (run row36653Orientation.signs 3 0x603254a13260) = box36653_13_gram0_run0 :=
  box36653_13_gram0_run0_eq

def box36653_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram0_run0 0 0 0 5 (101213395657588) false).map Grid.toRows)
def box36653_13_gram0_left : Option (Grid 11) := box36653_13_gram0_leftRows.map Grid.ofRows
theorem box36653_13_gram0_left_eq : splitChild? row36653Orientation.signs box36653_13_gram0_run0 0 0 0 5 (101213395657588) false = box36653_13_gram0_left := by decide +kernel

def box36653_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram0_run0 0 0 0 5 (101213395657588) true).map Grid.toRows)
def box36653_13_gram0_right : Option (Grid 11) := box36653_13_gram0_rightRows.map Grid.ofRows
theorem box36653_13_gram0_right_eq : splitChild? row36653Orientation.signs box36653_13_gram0_run0 0 0 0 5 (101213395657588) true = box36653_13_gram0_right := by decide +kernel

def box36653_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram0_left.bind (run row36653Orientation.signs 2 0x40515320))).map Grid.toRows)
def box36653_13_gram1_run0 : Option (Grid 11) := box36653_13_gram1_run0Rows.map Grid.ofRows
theorem box36653_13_gram1_run0_eq : (box36653_13_gram0_left.bind (run row36653Orientation.signs 2 0x40515320)) = box36653_13_gram1_run0 := by decide +kernel

theorem box36653_13_gram1_run : box36653_13_gram0_left.bind (run row36653Orientation.signs 2 0x40515320) = box36653_13_gram1_run0 :=
  box36653_13_gram1_run0_eq

def box36653_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_run0 0 0 0 8 (101213395657588) false).map Grid.toRows)
def box36653_13_gram1_left : Option (Grid 11) := box36653_13_gram1_leftRows.map Grid.ofRows
theorem box36653_13_gram1_left_eq : splitChild? row36653Orientation.signs box36653_13_gram1_run0 0 0 0 8 (101213395657588) false = box36653_13_gram1_left := by decide +kernel

def box36653_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_run0 0 0 0 8 (101213395657588) true).map Grid.toRows)
def box36653_13_gram1_right : Option (Grid 11) := box36653_13_gram1_rightRows.map Grid.ofRows
theorem box36653_13_gram1_right_eq : splitChild? row36653Orientation.signs box36653_13_gram1_run0 0 0 0 8 (101213395657588) true = box36653_13_gram1_right := by decide +kernel

theorem box36653_13_gram67_run : box36653_13_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram1_right

def box36653_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_right 0 0 5 8 (-101213395657589) false).map Grid.toRows)
def box36653_13_gram67_left : Option (Grid 11) := box36653_13_gram67_leftRows.map Grid.ofRows
theorem box36653_13_gram67_left_eq : splitChild? row36653Orientation.signs box36653_13_gram1_right 0 0 5 8 (-101213395657589) false = box36653_13_gram67_left := by decide +kernel

def box36653_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_right 0 0 5 8 (-101213395657589) true).map Grid.toRows)
def box36653_13_gram67_right : Option (Grid 11) := box36653_13_gram67_rightRows.map Grid.ofRows
theorem box36653_13_gram67_right_eq : splitChild? row36653Orientation.signs box36653_13_gram1_right 0 0 5 8 (-101213395657589) true = box36653_13_gram67_right := by decide +kernel

def box36653_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_13_gram164_run0 : Option (Grid 11) := box36653_13_gram164_run0Rows.map Grid.ofRows
theorem box36653_13_gram164_run0_eq : (box36653_13_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram164_run0 := by decide +kernel

theorem box36653_13_gram164_run : box36653_13_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram164_run0 :=
  box36653_13_gram164_run0_eq

def box36653_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_run0 0 0 0 8 (101213395657588) false).map Grid.toRows)
def box36653_13_gram164_left : Option (Grid 11) := box36653_13_gram164_leftRows.map Grid.ofRows
theorem box36653_13_gram164_left_eq : splitChild? row36653Orientation.signs box36653_13_gram164_run0 0 0 0 8 (101213395657588) false = box36653_13_gram164_left := by decide +kernel

def box36653_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_run0 0 0 0 8 (101213395657588) true).map Grid.toRows)
def box36653_13_gram164_right : Option (Grid 11) := box36653_13_gram164_rightRows.map Grid.ofRows
theorem box36653_13_gram164_right_eq : splitChild? row36653Orientation.signs box36653_13_gram164_run0 0 0 0 8 (101213395657588) true = box36653_13_gram164_right := by decide +kernel

theorem box36653_13_gram165_run : box36653_13_gram164_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram164_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram164_left

def box36653_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_left 0 0 5 8 (-101213395657589) false).map Grid.toRows)
def box36653_13_gram165_left : Option (Grid 11) := box36653_13_gram165_leftRows.map Grid.ofRows
theorem box36653_13_gram165_left_eq : splitChild? row36653Orientation.signs box36653_13_gram164_left 0 0 5 8 (-101213395657589) false = box36653_13_gram165_left := by decide +kernel

def box36653_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_left 0 0 5 8 (-101213395657589) true).map Grid.toRows)
def box36653_13_gram165_right : Option (Grid 11) := box36653_13_gram165_rightRows.map Grid.ofRows
theorem box36653_13_gram165_right_eq : splitChild? row36653Orientation.signs box36653_13_gram164_left 0 0 5 8 (-101213395657589) true = box36653_13_gram165_right := by decide +kernel

theorem box36653_13_gram166_run : box36653_13_gram165_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram165_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram165_left

def box36653_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram165_left 0 0 0 5 (150724620255937) false).map Grid.toRows)
def box36653_13_gram166_left : Option (Grid 11) := box36653_13_gram166_leftRows.map Grid.ofRows
theorem box36653_13_gram166_left_eq : splitChild? row36653Orientation.signs box36653_13_gram165_left 0 0 0 5 (150724620255937) false = box36653_13_gram166_left := by decide +kernel

def box36653_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram165_left 0 0 0 5 (150724620255937) true).map Grid.toRows)
def box36653_13_gram166_right : Option (Grid 11) := box36653_13_gram166_rightRows.map Grid.ofRows
theorem box36653_13_gram166_right_eq : splitChild? row36653Orientation.signs box36653_13_gram165_left 0 0 0 5 (150724620255937) true = box36653_13_gram166_right := by decide +kernel

theorem box36653_13_gram224_run : box36653_13_gram166_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram166_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram166_right

def box36653_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram166_right 0 0 0 8 (51702171059239) false).map Grid.toRows)
def box36653_13_gram224_left : Option (Grid 11) := box36653_13_gram224_leftRows.map Grid.ofRows
theorem box36653_13_gram224_left_eq : splitChild? row36653Orientation.signs box36653_13_gram166_right 0 0 0 8 (51702171059239) false = box36653_13_gram224_left := by decide +kernel

def box36653_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram166_right 0 0 0 8 (51702171059239) true).map Grid.toRows)
def box36653_13_gram224_right : Option (Grid 11) := box36653_13_gram224_rightRows.map Grid.ofRows
theorem box36653_13_gram224_right_eq : splitChild? row36653Orientation.signs box36653_13_gram166_right 0 0 0 8 (51702171059239) true = box36653_13_gram224_right := by decide +kernel

theorem box36653_13_gram266_run : box36653_13_gram224_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram224_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram224_right

def box36653_13_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram224_right 0 0 5 8 (-150724620255938) false).map Grid.toRows)
def box36653_13_gram266_left : Option (Grid 11) := box36653_13_gram266_leftRows.map Grid.ofRows
theorem box36653_13_gram266_left_eq : splitChild? row36653Orientation.signs box36653_13_gram224_right 0 0 5 8 (-150724620255938) false = box36653_13_gram266_left := by decide +kernel

def box36653_13_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram224_right 0 0 5 8 (-150724620255938) true).map Grid.toRows)
def box36653_13_gram266_right : Option (Grid 11) := box36653_13_gram266_rightRows.map Grid.ofRows
theorem box36653_13_gram266_right_eq : splitChild? row36653Orientation.signs box36653_13_gram224_right 0 0 5 8 (-150724620255938) true = box36653_13_gram266_right := by decide +kernel

theorem box36653_13_gram272_run : box36653_13_gram266_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram266_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram266_right

def box36653_13_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram266_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
def box36653_13_gram272_left : Option (Grid 11) := box36653_13_gram272_leftRows.map Grid.ofRows
theorem box36653_13_gram272_left_eq : splitChild? row36653Orientation.signs box36653_13_gram266_right 0 0 0 5 (175480232555112) false = box36653_13_gram272_left := by decide +kernel

def box36653_13_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram266_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
def box36653_13_gram272_right : Option (Grid 11) := box36653_13_gram272_rightRows.map Grid.ofRows
theorem box36653_13_gram272_right_eq : splitChild? row36653Orientation.signs box36653_13_gram266_right 0 0 0 5 (175480232555112) true = box36653_13_gram272_right := by decide +kernel

theorem box36653_13_gram331_run : box36653_13_gram165_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram165_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram165_right

def box36653_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram165_right 0 0 0 5 (150724620255937) false).map Grid.toRows)
def box36653_13_gram331_left : Option (Grid 11) := box36653_13_gram331_leftRows.map Grid.ofRows
theorem box36653_13_gram331_left_eq : splitChild? row36653Orientation.signs box36653_13_gram165_right 0 0 0 5 (150724620255937) false = box36653_13_gram331_left := by decide +kernel

def box36653_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram165_right 0 0 0 5 (150724620255937) true).map Grid.toRows)
def box36653_13_gram331_right : Option (Grid 11) := box36653_13_gram331_rightRows.map Grid.ofRows
theorem box36653_13_gram331_right_eq : splitChild? row36653Orientation.signs box36653_13_gram165_right 0 0 0 5 (150724620255937) true = box36653_13_gram331_right := by decide +kernel

def box36653_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram331_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_13_gram365_run0 : Option (Grid 11) := box36653_13_gram365_run0Rows.map Grid.ofRows
theorem box36653_13_gram365_run0_eq : (box36653_13_gram331_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram365_run0 := by decide +kernel

theorem box36653_13_gram365_run : box36653_13_gram331_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram365_run0 :=
  box36653_13_gram365_run0_eq

def box36653_13_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_run0 0 0 5 8 (-51702171059240) false).map Grid.toRows)
def box36653_13_gram365_left : Option (Grid 11) := box36653_13_gram365_leftRows.map Grid.ofRows
theorem box36653_13_gram365_left_eq : splitChild? row36653Orientation.signs box36653_13_gram365_run0 0 0 5 8 (-51702171059240) false = box36653_13_gram365_left := by decide +kernel

def box36653_13_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_run0 0 0 5 8 (-51702171059240) true).map Grid.toRows)
def box36653_13_gram365_right : Option (Grid 11) := box36653_13_gram365_rightRows.map Grid.ofRows
theorem box36653_13_gram365_right_eq : splitChild? row36653Orientation.signs box36653_13_gram365_run0 0 0 5 8 (-51702171059240) true = box36653_13_gram365_right := by decide +kernel

theorem box36653_13_gram366_run : box36653_13_gram365_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram365_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram365_left

def box36653_13_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_left 0 0 0 8 (51702171059239) false).map Grid.toRows)
def box36653_13_gram366_left : Option (Grid 11) := box36653_13_gram366_leftRows.map Grid.ofRows
theorem box36653_13_gram366_left_eq : splitChild? row36653Orientation.signs box36653_13_gram365_left 0 0 0 8 (51702171059239) false = box36653_13_gram366_left := by decide +kernel

def box36653_13_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_left 0 0 0 8 (51702171059239) true).map Grid.toRows)
def box36653_13_gram366_right : Option (Grid 11) := box36653_13_gram366_rightRows.map Grid.ofRows
theorem box36653_13_gram366_right_eq : splitChild? row36653Orientation.signs box36653_13_gram365_left 0 0 0 8 (51702171059239) true = box36653_13_gram366_right := by decide +kernel

theorem box36653_13_gram384_run : box36653_13_gram366_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram366_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram366_right

def box36653_13_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram366_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
def box36653_13_gram384_left : Option (Grid 11) := box36653_13_gram384_leftRows.map Grid.ofRows
theorem box36653_13_gram384_left_eq : splitChild? row36653Orientation.signs box36653_13_gram366_right 0 0 0 5 (175480232555112) false = box36653_13_gram384_left := by decide +kernel

def box36653_13_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram366_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
def box36653_13_gram384_right : Option (Grid 11) := box36653_13_gram384_rightRows.map Grid.ofRows
theorem box36653_13_gram384_right_eq : splitChild? row36653Orientation.signs box36653_13_gram366_right 0 0 0 5 (175480232555112) true = box36653_13_gram384_right := by decide +kernel

theorem box36653_13_gram460_run : box36653_13_gram164_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram164_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram164_right

def box36653_13_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_right 0 0 5 8 (-101213395657589) false).map Grid.toRows)
def box36653_13_gram460_left : Option (Grid 11) := box36653_13_gram460_leftRows.map Grid.ofRows
theorem box36653_13_gram460_left_eq : splitChild? row36653Orientation.signs box36653_13_gram164_right 0 0 5 8 (-101213395657589) false = box36653_13_gram460_left := by decide +kernel

def box36653_13_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram164_right 0 0 5 8 (-101213395657589) true).map Grid.toRows)
def box36653_13_gram460_right : Option (Grid 11) := box36653_13_gram460_rightRows.map Grid.ofRows
theorem box36653_13_gram460_right_eq : splitChild? row36653Orientation.signs box36653_13_gram164_right 0 0 5 8 (-101213395657589) true = box36653_13_gram460_right := by decide +kernel

theorem box36653_13_gram520_run : box36653_13_gram460_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram460_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram460_right

def box36653_13_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram460_right 0 0 0 5 (150724620255937) false).map Grid.toRows)
def box36653_13_gram520_left : Option (Grid 11) := box36653_13_gram520_leftRows.map Grid.ofRows
theorem box36653_13_gram520_left_eq : splitChild? row36653Orientation.signs box36653_13_gram460_right 0 0 0 5 (150724620255937) false = box36653_13_gram520_left := by decide +kernel

def box36653_13_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram460_right 0 0 0 5 (150724620255937) true).map Grid.toRows)
def box36653_13_gram520_right : Option (Grid 11) := box36653_13_gram520_rightRows.map Grid.ofRows
theorem box36653_13_gram520_right_eq : splitChild? row36653Orientation.signs box36653_13_gram460_right 0 0 0 5 (150724620255937) true = box36653_13_gram520_right := by decide +kernel

theorem box36653_13_gram582_run : box36653_13_gram520_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram520_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram520_right

def box36653_13_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram520_right 0 0 0 8 (150724620255937) false).map Grid.toRows)
def box36653_13_gram582_left : Option (Grid 11) := box36653_13_gram582_leftRows.map Grid.ofRows
theorem box36653_13_gram582_left_eq : splitChild? row36653Orientation.signs box36653_13_gram520_right 0 0 0 8 (150724620255937) false = box36653_13_gram582_left := by decide +kernel

def box36653_13_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram520_right 0 0 0 8 (150724620255937) true).map Grid.toRows)
def box36653_13_gram582_right : Option (Grid 11) := box36653_13_gram582_rightRows.map Grid.ofRows
theorem box36653_13_gram582_right_eq : splitChild? row36653Orientation.signs box36653_13_gram520_right 0 0 0 8 (150724620255937) true = box36653_13_gram582_right := by decide +kernel

theorem box36653_13_gram583_run : box36653_13_gram582_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram582_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram582_left

def box36653_13_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram582_left 0 0 5 8 (-51702171059240) false).map Grid.toRows)
def box36653_13_gram583_left : Option (Grid 11) := box36653_13_gram583_leftRows.map Grid.ofRows
theorem box36653_13_gram583_left_eq : splitChild? row36653Orientation.signs box36653_13_gram582_left 0 0 5 8 (-51702171059240) false = box36653_13_gram583_left := by decide +kernel

def box36653_13_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram582_left 0 0 5 8 (-51702171059240) true).map Grid.toRows)
def box36653_13_gram583_right : Option (Grid 11) := box36653_13_gram583_rightRows.map Grid.ofRows
theorem box36653_13_gram583_right_eq : splitChild? row36653Orientation.signs box36653_13_gram582_left 0 0 5 8 (-51702171059240) true = box36653_13_gram583_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
