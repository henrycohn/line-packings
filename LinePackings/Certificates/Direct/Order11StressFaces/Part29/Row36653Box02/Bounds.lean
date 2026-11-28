module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
def box36653_2_start : Option (Grid 11) := box36653_2_startRows.map Grid.ofRows
theorem box36653_2_start_eq : (some (angleStart row36653Pattern row36653Cuts (195077464062342, 195507329128337))) = box36653_2_start := by decide +kernel

def box36653_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_start.bind (run row36653Orientation.signs 2 0x54a13260))).map Grid.toRows)
def box36653_2_gram0_run0 : Option (Grid 11) := box36653_2_gram0_run0Rows.map Grid.ofRows
theorem box36653_2_gram0_run0_eq : (box36653_2_start.bind (run row36653Orientation.signs 2 0x54a13260)) = box36653_2_gram0_run0 := by decide +kernel

theorem box36653_2_gram0_run : box36653_2_start.bind (run row36653Orientation.signs 2 0x54a13260) = box36653_2_gram0_run0 :=
  box36653_2_gram0_run0_eq

def box36653_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram0_run0 0 0 0 5 (92215466141150) false).map Grid.toRows)
def box36653_2_gram0_left : Option (Grid 11) := box36653_2_gram0_leftRows.map Grid.ofRows
theorem box36653_2_gram0_left_eq : splitChild? row36653Orientation.signs box36653_2_gram0_run0 0 0 0 5 (92215466141150) false = box36653_2_gram0_left := by decide +kernel

def box36653_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram0_run0 0 0 0 5 (92215466141150) true).map Grid.toRows)
def box36653_2_gram0_right : Option (Grid 11) := box36653_2_gram0_rightRows.map Grid.ofRows
theorem box36653_2_gram0_right_eq : splitChild? row36653Orientation.signs box36653_2_gram0_run0 0 0 0 5 (92215466141150) true = box36653_2_gram0_right := by decide +kernel

def box36653_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_2_gram102_run0 : Option (Grid 11) := box36653_2_gram102_run0Rows.map Grid.ofRows
theorem box36653_2_gram102_run0_eq : (box36653_2_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_2_gram102_run0 := by decide +kernel

theorem box36653_2_gram102_run : box36653_2_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_2_gram102_run0 :=
  box36653_2_gram102_run0_eq

def box36653_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_run0 0 0 0 8 (92215466141150) false).map Grid.toRows)
def box36653_2_gram102_left : Option (Grid 11) := box36653_2_gram102_leftRows.map Grid.ofRows
theorem box36653_2_gram102_left_eq : splitChild? row36653Orientation.signs box36653_2_gram102_run0 0 0 0 8 (92215466141150) false = box36653_2_gram102_left := by decide +kernel

def box36653_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_run0 0 0 0 8 (92215466141150) true).map Grid.toRows)
def box36653_2_gram102_right : Option (Grid 11) := box36653_2_gram102_rightRows.map Grid.ofRows
theorem box36653_2_gram102_right_eq : splitChild? row36653Orientation.signs box36653_2_gram102_run0 0 0 0 8 (92215466141150) true = box36653_2_gram102_right := by decide +kernel

theorem box36653_2_gram103_run : box36653_2_gram102_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram102_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram102_left

def box36653_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_left 0 0 5 8 (-92215466141151) false).map Grid.toRows)
def box36653_2_gram103_left : Option (Grid 11) := box36653_2_gram103_leftRows.map Grid.ofRows
theorem box36653_2_gram103_left_eq : splitChild? row36653Orientation.signs box36653_2_gram102_left 0 0 5 8 (-92215466141151) false = box36653_2_gram103_left := by decide +kernel

def box36653_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_left 0 0 5 8 (-92215466141151) true).map Grid.toRows)
def box36653_2_gram103_right : Option (Grid 11) := box36653_2_gram103_rightRows.map Grid.ofRows
theorem box36653_2_gram103_right_eq : splitChild? row36653Orientation.signs box36653_2_gram102_left 0 0 5 8 (-92215466141151) true = box36653_2_gram103_right := by decide +kernel

theorem box36653_2_gram104_run : box36653_2_gram103_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram103_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram103_left

def box36653_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram103_left 0 0 0 5 (143861397634743) false).map Grid.toRows)
def box36653_2_gram104_left : Option (Grid 11) := box36653_2_gram104_leftRows.map Grid.ofRows
theorem box36653_2_gram104_left_eq : splitChild? row36653Orientation.signs box36653_2_gram103_left 0 0 0 5 (143861397634743) false = box36653_2_gram104_left := by decide +kernel

def box36653_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram103_left 0 0 0 5 (143861397634743) true).map Grid.toRows)
def box36653_2_gram104_right : Option (Grid 11) := box36653_2_gram104_rightRows.map Grid.ofRows
theorem box36653_2_gram104_right_eq : splitChild? row36653Orientation.signs box36653_2_gram103_left 0 0 0 5 (143861397634743) true = box36653_2_gram104_right := by decide +kernel

theorem box36653_2_gram224_run : box36653_2_gram102_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram102_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram102_right

def box36653_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_right 0 0 5 8 (-92215466141151) false).map Grid.toRows)
def box36653_2_gram224_left : Option (Grid 11) := box36653_2_gram224_leftRows.map Grid.ofRows
theorem box36653_2_gram224_left_eq : splitChild? row36653Orientation.signs box36653_2_gram102_right 0 0 5 8 (-92215466141151) false = box36653_2_gram224_left := by decide +kernel

def box36653_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram102_right 0 0 5 8 (-92215466141151) true).map Grid.toRows)
def box36653_2_gram224_right : Option (Grid 11) := box36653_2_gram224_rightRows.map Grid.ofRows
theorem box36653_2_gram224_right_eq : splitChild? row36653Orientation.signs box36653_2_gram102_right 0 0 5 8 (-92215466141151) true = box36653_2_gram224_right := by decide +kernel

theorem box36653_2_gram268_run : box36653_2_gram224_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram224_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram224_right

def box36653_2_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram224_right 0 0 0 5 (143861397634743) false).map Grid.toRows)
def box36653_2_gram268_left : Option (Grid 11) := box36653_2_gram268_leftRows.map Grid.ofRows
theorem box36653_2_gram268_left_eq : splitChild? row36653Orientation.signs box36653_2_gram224_right 0 0 0 5 (143861397634743) false = box36653_2_gram268_left := by decide +kernel

def box36653_2_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram224_right 0 0 0 5 (143861397634743) true).map Grid.toRows)
def box36653_2_gram268_right : Option (Grid 11) := box36653_2_gram268_rightRows.map Grid.ofRows
theorem box36653_2_gram268_right_eq : splitChild? row36653Orientation.signs box36653_2_gram224_right 0 0 0 5 (143861397634743) true = box36653_2_gram268_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
