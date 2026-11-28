module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
def box36653_4_start : Option (Grid 11) := box36653_4_startRows.map Grid.ofRows
theorem box36653_4_start_eq : (some (angleStart row36653Pattern row36653Cuts (195937194194333, 196367059260328))) = box36653_4_start := by decide +kernel

def box36653_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_start.bind (run row36653Orientation.signs 4 0x3260603254a13260))).map Grid.toRows)
def box36653_4_gram0_run0 : Option (Grid 11) := box36653_4_gram0_run0Rows.map Grid.ofRows
theorem box36653_4_gram0_run0_eq : (box36653_4_start.bind (run row36653Orientation.signs 4 0x3260603254a13260)) = box36653_4_gram0_run0 := by decide +kernel

theorem box36653_4_gram0_run : box36653_4_start.bind (run row36653Orientation.signs 4 0x3260603254a13260) = box36653_4_gram0_run0 :=
  box36653_4_gram0_run0_eq

def box36653_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram0_run0 0 0 0 5 (93839636603959) false).map Grid.toRows)
def box36653_4_gram0_left : Option (Grid 11) := box36653_4_gram0_leftRows.map Grid.ofRows
theorem box36653_4_gram0_left_eq : splitChild? row36653Orientation.signs box36653_4_gram0_run0 0 0 0 5 (93839636603959) false = box36653_4_gram0_left := by decide +kernel

def box36653_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram0_run0 0 0 0 5 (93839636603959) true).map Grid.toRows)
def box36653_4_gram0_right : Option (Grid 11) := box36653_4_gram0_rightRows.map Grid.ofRows
theorem box36653_4_gram0_right_eq : splitChild? row36653Orientation.signs box36653_4_gram0_run0 0 0 0 5 (93839636603959) true = box36653_4_gram0_right := by decide +kernel

theorem box36653_4_gram1_run : box36653_4_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram0_left

def box36653_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram0_left 0 0 0 8 (93839636603959) false).map Grid.toRows)
def box36653_4_gram1_left : Option (Grid 11) := box36653_4_gram1_leftRows.map Grid.ofRows
theorem box36653_4_gram1_left_eq : splitChild? row36653Orientation.signs box36653_4_gram0_left 0 0 0 8 (93839636603959) false = box36653_4_gram1_left := by decide +kernel

def box36653_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram0_left 0 0 0 8 (93839636603959) true).map Grid.toRows)
def box36653_4_gram1_right : Option (Grid 11) := box36653_4_gram1_rightRows.map Grid.ofRows
theorem box36653_4_gram1_right_eq : splitChild? row36653Orientation.signs box36653_4_gram0_left 0 0 0 8 (93839636603959) true = box36653_4_gram1_right := by decide +kernel

def box36653_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_4_gram118_run0 : Option (Grid 11) := box36653_4_gram118_run0Rows.map Grid.ofRows
theorem box36653_4_gram118_run0_eq : (box36653_4_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_4_gram118_run0 := by decide +kernel

theorem box36653_4_gram118_run : box36653_4_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_4_gram118_run0 :=
  box36653_4_gram118_run0_eq

def box36653_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_run0 0 0 0 8 (93839636603959) false).map Grid.toRows)
def box36653_4_gram118_left : Option (Grid 11) := box36653_4_gram118_leftRows.map Grid.ofRows
theorem box36653_4_gram118_left_eq : splitChild? row36653Orientation.signs box36653_4_gram118_run0 0 0 0 8 (93839636603959) false = box36653_4_gram118_left := by decide +kernel

def box36653_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_run0 0 0 0 8 (93839636603959) true).map Grid.toRows)
def box36653_4_gram118_right : Option (Grid 11) := box36653_4_gram118_rightRows.map Grid.ofRows
theorem box36653_4_gram118_right_eq : splitChild? row36653Orientation.signs box36653_4_gram118_run0 0 0 0 8 (93839636603959) true = box36653_4_gram118_right := by decide +kernel

theorem box36653_4_gram119_run : box36653_4_gram118_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram118_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram118_left

def box36653_4_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_left 0 0 5 8 (-93839636603959) false).map Grid.toRows)
def box36653_4_gram119_left : Option (Grid 11) := box36653_4_gram119_leftRows.map Grid.ofRows
theorem box36653_4_gram119_left_eq : splitChild? row36653Orientation.signs box36653_4_gram118_left 0 0 5 8 (-93839636603959) false = box36653_4_gram119_left := by decide +kernel

def box36653_4_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_left 0 0 5 8 (-93839636603959) true).map Grid.toRows)
def box36653_4_gram119_right : Option (Grid 11) := box36653_4_gram119_rightRows.map Grid.ofRows
theorem box36653_4_gram119_right_eq : splitChild? row36653Orientation.signs box36653_4_gram118_left 0 0 5 8 (-93839636603959) true = box36653_4_gram119_right := by decide +kernel

theorem box36653_4_gram120_run : box36653_4_gram119_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram119_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram119_left

def box36653_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram119_left 0 0 0 5 (145103347932143) false).map Grid.toRows)
def box36653_4_gram120_left : Option (Grid 11) := box36653_4_gram120_leftRows.map Grid.ofRows
theorem box36653_4_gram120_left_eq : splitChild? row36653Orientation.signs box36653_4_gram119_left 0 0 0 5 (145103347932143) false = box36653_4_gram120_left := by decide +kernel

def box36653_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram119_left 0 0 0 5 (145103347932143) true).map Grid.toRows)
def box36653_4_gram120_right : Option (Grid 11) := box36653_4_gram120_rightRows.map Grid.ofRows
theorem box36653_4_gram120_right_eq : splitChild? row36653Orientation.signs box36653_4_gram119_left 0 0 0 5 (145103347932143) true = box36653_4_gram120_right := by decide +kernel

theorem box36653_4_gram246_run : box36653_4_gram118_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram118_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram118_right

def box36653_4_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_right 0 0 5 8 (-93839636603959) false).map Grid.toRows)
def box36653_4_gram246_left : Option (Grid 11) := box36653_4_gram246_leftRows.map Grid.ofRows
theorem box36653_4_gram246_left_eq : splitChild? row36653Orientation.signs box36653_4_gram118_right 0 0 5 8 (-93839636603959) false = box36653_4_gram246_left := by decide +kernel

def box36653_4_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram118_right 0 0 5 8 (-93839636603959) true).map Grid.toRows)
def box36653_4_gram246_right : Option (Grid 11) := box36653_4_gram246_rightRows.map Grid.ofRows
theorem box36653_4_gram246_right_eq : splitChild? row36653Orientation.signs box36653_4_gram118_right 0 0 5 8 (-93839636603959) true = box36653_4_gram246_right := by decide +kernel

theorem box36653_4_gram247_run : box36653_4_gram246_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram246_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram246_left

def box36653_4_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram246_left 0 0 0 5 (145103347932143) false).map Grid.toRows)
def box36653_4_gram247_left : Option (Grid 11) := box36653_4_gram247_leftRows.map Grid.ofRows
theorem box36653_4_gram247_left_eq : splitChild? row36653Orientation.signs box36653_4_gram246_left 0 0 0 5 (145103347932143) false = box36653_4_gram247_left := by decide +kernel

def box36653_4_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram246_left 0 0 0 5 (145103347932143) true).map Grid.toRows)
def box36653_4_gram247_right : Option (Grid 11) := box36653_4_gram247_rightRows.map Grid.ofRows
theorem box36653_4_gram247_right_eq : splitChild? row36653Orientation.signs box36653_4_gram246_left 0 0 0 5 (145103347932143) true = box36653_4_gram247_right := by decide +kernel

theorem box36653_4_gram302_run : box36653_4_gram246_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram246_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram246_right

def box36653_4_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram246_right 0 0 0 5 (145103347932143) false).map Grid.toRows)
def box36653_4_gram302_left : Option (Grid 11) := box36653_4_gram302_leftRows.map Grid.ofRows
theorem box36653_4_gram302_left_eq : splitChild? row36653Orientation.signs box36653_4_gram246_right 0 0 0 5 (145103347932143) false = box36653_4_gram302_left := by decide +kernel

def box36653_4_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram246_right 0 0 0 5 (145103347932143) true).map Grid.toRows)
def box36653_4_gram302_right : Option (Grid 11) := box36653_4_gram302_rightRows.map Grid.ofRows
theorem box36653_4_gram302_right_eq : splitChild? row36653Orientation.signs box36653_4_gram246_right 0 0 0 5 (145103347932143) true = box36653_4_gram302_right := by decide +kernel

def box36653_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram302_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
def box36653_4_gram336_run0 : Option (Grid 11) := box36653_4_gram336_run0Rows.map Grid.ofRows
theorem box36653_4_gram336_run0_eq : (box36653_4_gram302_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram336_run0 := by decide +kernel

theorem box36653_4_gram336_run : box36653_4_gram302_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram336_run0 :=
  box36653_4_gram336_run0_eq

def box36653_4_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram336_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
def box36653_4_gram336_left : Option (Grid 11) := box36653_4_gram336_leftRows.map Grid.ofRows
theorem box36653_4_gram336_left_eq : splitChild? row36653Orientation.signs box36653_4_gram336_run0 0 0 0 8 (145103347932143) false = box36653_4_gram336_left := by decide +kernel

def box36653_4_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram336_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
def box36653_4_gram336_right : Option (Grid 11) := box36653_4_gram336_rightRows.map Grid.ofRows
theorem box36653_4_gram336_right_eq : splitChild? row36653Orientation.signs box36653_4_gram336_run0 0 0 0 8 (145103347932143) true = box36653_4_gram336_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
