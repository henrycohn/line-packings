module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
def box36653_11_start : Option (Grid 11) := box36653_11_startRows.map Grid.ofRows
theorem box36653_11_start_eq : (some (angleStart row36653Pattern row36653Cuts (198946249656300, 199376114722296))) = box36653_11_start := by decide +kernel

def box36653_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_start.bind (run row36653Orientation.signs 3 0x603254a13260))).map Grid.toRows)
def box36653_11_gram0_run0 : Option (Grid 11) := box36653_11_gram0_run0Rows.map Grid.ofRows
theorem box36653_11_gram0_run0_eq : (box36653_11_start.bind (run row36653Orientation.signs 3 0x603254a13260)) = box36653_11_gram0_run0 := by decide +kernel

theorem box36653_11_gram0_run : box36653_11_start.bind (run row36653Orientation.signs 3 0x603254a13260) = box36653_11_gram0_run0 :=
  box36653_11_gram0_run0_eq

def box36653_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram0_run0 0 0 0 5 (99565591750783) false).map Grid.toRows)
def box36653_11_gram0_left : Option (Grid 11) := box36653_11_gram0_leftRows.map Grid.ofRows
theorem box36653_11_gram0_left_eq : splitChild? row36653Orientation.signs box36653_11_gram0_run0 0 0 0 5 (99565591750783) false = box36653_11_gram0_left := by decide +kernel

def box36653_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram0_run0 0 0 0 5 (99565591750783) true).map Grid.toRows)
def box36653_11_gram0_right : Option (Grid 11) := box36653_11_gram0_rightRows.map Grid.ofRows
theorem box36653_11_gram0_right_eq : splitChild? row36653Orientation.signs box36653_11_gram0_run0 0 0 0 5 (99565591750783) true = box36653_11_gram0_right := by decide +kernel

theorem box36653_11_gram1_run : box36653_11_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram0_left

def box36653_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram0_left 0 0 0 8 (99565591750783) false).map Grid.toRows)
def box36653_11_gram1_left : Option (Grid 11) := box36653_11_gram1_leftRows.map Grid.ofRows
theorem box36653_11_gram1_left_eq : splitChild? row36653Orientation.signs box36653_11_gram0_left 0 0 0 8 (99565591750783) false = box36653_11_gram1_left := by decide +kernel

def box36653_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram0_left 0 0 0 8 (99565591750783) true).map Grid.toRows)
def box36653_11_gram1_right : Option (Grid 11) := box36653_11_gram1_rightRows.map Grid.ofRows
theorem box36653_11_gram1_right_eq : splitChild? row36653Orientation.signs box36653_11_gram0_left 0 0 0 8 (99565591750783) true = box36653_11_gram1_right := by decide +kernel

def box36653_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_11_gram158_run0 : Option (Grid 11) := box36653_11_gram158_run0Rows.map Grid.ofRows
theorem box36653_11_gram158_run0_eq : (box36653_11_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram158_run0 := by decide +kernel

theorem box36653_11_gram158_run : box36653_11_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram158_run0 :=
  box36653_11_gram158_run0_eq

def box36653_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_run0 0 0 0 8 (99565591750783) false).map Grid.toRows)
def box36653_11_gram158_left : Option (Grid 11) := box36653_11_gram158_leftRows.map Grid.ofRows
theorem box36653_11_gram158_left_eq : splitChild? row36653Orientation.signs box36653_11_gram158_run0 0 0 0 8 (99565591750783) false = box36653_11_gram158_left := by decide +kernel

def box36653_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_run0 0 0 0 8 (99565591750783) true).map Grid.toRows)
def box36653_11_gram158_right : Option (Grid 11) := box36653_11_gram158_rightRows.map Grid.ofRows
theorem box36653_11_gram158_right_eq : splitChild? row36653Orientation.signs box36653_11_gram158_run0 0 0 0 8 (99565591750783) true = box36653_11_gram158_right := by decide +kernel

theorem box36653_11_gram159_run : box36653_11_gram158_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram158_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram158_left

def box36653_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_left 0 0 5 8 (-99565591750783) false).map Grid.toRows)
def box36653_11_gram159_left : Option (Grid 11) := box36653_11_gram159_leftRows.map Grid.ofRows
theorem box36653_11_gram159_left_eq : splitChild? row36653Orientation.signs box36653_11_gram158_left 0 0 5 8 (-99565591750783) false = box36653_11_gram159_left := by decide +kernel

def box36653_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_left 0 0 5 8 (-99565591750783) true).map Grid.toRows)
def box36653_11_gram159_right : Option (Grid 11) := box36653_11_gram159_rightRows.map Grid.ofRows
theorem box36653_11_gram159_right_eq : splitChild? row36653Orientation.signs box36653_11_gram158_left 0 0 5 8 (-99565591750783) true = box36653_11_gram159_right := by decide +kernel

theorem box36653_11_gram160_run : box36653_11_gram159_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram159_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram159_left

def box36653_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram159_left 0 0 0 5 (149470853236539) false).map Grid.toRows)
def box36653_11_gram160_left : Option (Grid 11) := box36653_11_gram160_leftRows.map Grid.ofRows
theorem box36653_11_gram160_left_eq : splitChild? row36653Orientation.signs box36653_11_gram159_left 0 0 0 5 (149470853236539) false = box36653_11_gram160_left := by decide +kernel

def box36653_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram159_left 0 0 0 5 (149470853236539) true).map Grid.toRows)
def box36653_11_gram160_right : Option (Grid 11) := box36653_11_gram160_rightRows.map Grid.ofRows
theorem box36653_11_gram160_right_eq : splitChild? row36653Orientation.signs box36653_11_gram159_left 0 0 0 5 (149470853236539) true = box36653_11_gram160_right := by decide +kernel

def box36653_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram160_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_11_gram212_run0 : Option (Grid 11) := box36653_11_gram212_run0Rows.map Grid.ofRows
theorem box36653_11_gram212_run0_eq : (box36653_11_gram160_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram212_run0 := by decide +kernel

theorem box36653_11_gram212_run : box36653_11_gram160_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram212_run0 :=
  box36653_11_gram212_run0_eq

def box36653_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram212_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
def box36653_11_gram212_left : Option (Grid 11) := box36653_11_gram212_leftRows.map Grid.ofRows
theorem box36653_11_gram212_left_eq : splitChild? row36653Orientation.signs box36653_11_gram212_run0 0 0 0 8 (49660330265026) false = box36653_11_gram212_left := by decide +kernel

def box36653_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram212_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
def box36653_11_gram212_right : Option (Grid 11) := box36653_11_gram212_rightRows.map Grid.ofRows
theorem box36653_11_gram212_right_eq : splitChild? row36653Orientation.signs box36653_11_gram212_run0 0 0 0 8 (49660330265026) true = box36653_11_gram212_right := by decide +kernel

theorem box36653_11_gram246_run : box36653_11_gram212_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram212_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram212_right

def box36653_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram212_right 0 0 5 8 (-149470853236540) false).map Grid.toRows)
def box36653_11_gram246_left : Option (Grid 11) := box36653_11_gram246_leftRows.map Grid.ofRows
theorem box36653_11_gram246_left_eq : splitChild? row36653Orientation.signs box36653_11_gram212_right 0 0 5 8 (-149470853236540) false = box36653_11_gram246_left := by decide +kernel

def box36653_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram212_right 0 0 5 8 (-149470853236540) true).map Grid.toRows)
def box36653_11_gram246_right : Option (Grid 11) := box36653_11_gram246_rightRows.map Grid.ofRows
theorem box36653_11_gram246_right_eq : splitChild? row36653Orientation.signs box36653_11_gram212_right 0 0 5 8 (-149470853236540) true = box36653_11_gram246_right := by decide +kernel

theorem box36653_11_gram252_run : box36653_11_gram246_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram246_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram246_right

def box36653_11_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram246_right 0 0 0 5 (174423483979417) false).map Grid.toRows)
def box36653_11_gram252_left : Option (Grid 11) := box36653_11_gram252_leftRows.map Grid.ofRows
theorem box36653_11_gram252_left_eq : splitChild? row36653Orientation.signs box36653_11_gram246_right 0 0 0 5 (174423483979417) false = box36653_11_gram252_left := by decide +kernel

def box36653_11_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram246_right 0 0 0 5 (174423483979417) true).map Grid.toRows)
def box36653_11_gram252_right : Option (Grid 11) := box36653_11_gram252_rightRows.map Grid.ofRows
theorem box36653_11_gram252_right_eq : splitChild? row36653Orientation.signs box36653_11_gram246_right 0 0 0 5 (174423483979417) true = box36653_11_gram252_right := by decide +kernel

theorem box36653_11_gram305_run : box36653_11_gram159_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram159_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram159_right

def box36653_11_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram159_right 0 0 0 5 (149470853236539) false).map Grid.toRows)
def box36653_11_gram305_left : Option (Grid 11) := box36653_11_gram305_leftRows.map Grid.ofRows
theorem box36653_11_gram305_left_eq : splitChild? row36653Orientation.signs box36653_11_gram159_right 0 0 0 5 (149470853236539) false = box36653_11_gram305_left := by decide +kernel

def box36653_11_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram159_right 0 0 0 5 (149470853236539) true).map Grid.toRows)
def box36653_11_gram305_right : Option (Grid 11) := box36653_11_gram305_rightRows.map Grid.ofRows
theorem box36653_11_gram305_right_eq : splitChild? row36653Orientation.signs box36653_11_gram159_right 0 0 0 5 (149470853236539) true = box36653_11_gram305_right := by decide +kernel

theorem box36653_11_gram333_run : box36653_11_gram305_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram305_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram305_right

def box36653_11_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram305_right 0 0 0 8 (49660330265026) false).map Grid.toRows)
def box36653_11_gram333_left : Option (Grid 11) := box36653_11_gram333_leftRows.map Grid.ofRows
theorem box36653_11_gram333_left_eq : splitChild? row36653Orientation.signs box36653_11_gram305_right 0 0 0 8 (49660330265026) false = box36653_11_gram333_left := by decide +kernel

def box36653_11_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram305_right 0 0 0 8 (49660330265026) true).map Grid.toRows)
def box36653_11_gram333_right : Option (Grid 11) := box36653_11_gram333_rightRows.map Grid.ofRows
theorem box36653_11_gram333_right_eq : splitChild? row36653Orientation.signs box36653_11_gram305_right 0 0 0 8 (49660330265026) true = box36653_11_gram333_right := by decide +kernel

theorem box36653_11_gram353_run : box36653_11_gram333_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram333_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram333_right

def box36653_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram333_right 0 0 5 8 (-49660330265027) false).map Grid.toRows)
def box36653_11_gram353_left : Option (Grid 11) := box36653_11_gram353_leftRows.map Grid.ofRows
theorem box36653_11_gram353_left_eq : splitChild? row36653Orientation.signs box36653_11_gram333_right 0 0 5 8 (-49660330265027) false = box36653_11_gram353_left := by decide +kernel

def box36653_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram333_right 0 0 5 8 (-49660330265027) true).map Grid.toRows)
def box36653_11_gram353_right : Option (Grid 11) := box36653_11_gram353_rightRows.map Grid.ofRows
theorem box36653_11_gram353_right_eq : splitChild? row36653Orientation.signs box36653_11_gram333_right 0 0 5 8 (-49660330265027) true = box36653_11_gram353_right := by decide +kernel

theorem box36653_11_gram418_run : box36653_11_gram158_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram158_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram158_right

def box36653_11_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_right 0 0 5 8 (-99565591750783) false).map Grid.toRows)
def box36653_11_gram418_left : Option (Grid 11) := box36653_11_gram418_leftRows.map Grid.ofRows
theorem box36653_11_gram418_left_eq : splitChild? row36653Orientation.signs box36653_11_gram158_right 0 0 5 8 (-99565591750783) false = box36653_11_gram418_left := by decide +kernel

def box36653_11_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram158_right 0 0 5 8 (-99565591750783) true).map Grid.toRows)
def box36653_11_gram418_right : Option (Grid 11) := box36653_11_gram418_rightRows.map Grid.ofRows
theorem box36653_11_gram418_right_eq : splitChild? row36653Orientation.signs box36653_11_gram158_right 0 0 5 8 (-99565591750783) true = box36653_11_gram418_right := by decide +kernel

theorem box36653_11_gram419_run : box36653_11_gram418_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram418_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram418_left

def box36653_11_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram418_left 0 0 0 5 (149470853236539) false).map Grid.toRows)
def box36653_11_gram419_left : Option (Grid 11) := box36653_11_gram419_leftRows.map Grid.ofRows
theorem box36653_11_gram419_left_eq : splitChild? row36653Orientation.signs box36653_11_gram418_left 0 0 0 5 (149470853236539) false = box36653_11_gram419_left := by decide +kernel

def box36653_11_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram418_left 0 0 0 5 (149470853236539) true).map Grid.toRows)
def box36653_11_gram419_right : Option (Grid 11) := box36653_11_gram419_rightRows.map Grid.ofRows
theorem box36653_11_gram419_right_eq : splitChild? row36653Orientation.signs box36653_11_gram418_left 0 0 0 5 (149470853236539) true = box36653_11_gram419_right := by decide +kernel

theorem box36653_11_gram486_run : box36653_11_gram418_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram418_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram418_right

def box36653_11_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram418_right 0 0 0 5 (149470853236539) false).map Grid.toRows)
def box36653_11_gram486_left : Option (Grid 11) := box36653_11_gram486_leftRows.map Grid.ofRows
theorem box36653_11_gram486_left_eq : splitChild? row36653Orientation.signs box36653_11_gram418_right 0 0 0 5 (149470853236539) false = box36653_11_gram486_left := by decide +kernel

def box36653_11_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram418_right 0 0 0 5 (149470853236539) true).map Grid.toRows)
def box36653_11_gram486_right : Option (Grid 11) := box36653_11_gram486_rightRows.map Grid.ofRows
theorem box36653_11_gram486_right_eq : splitChild? row36653Orientation.signs box36653_11_gram418_right 0 0 0 5 (149470853236539) true = box36653_11_gram486_right := by decide +kernel

def box36653_11_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram486_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_11_gram544_run0 : Option (Grid 11) := box36653_11_gram544_run0Rows.map Grid.ofRows
theorem box36653_11_gram544_run0_eq : (box36653_11_gram486_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram544_run0 := by decide +kernel

theorem box36653_11_gram544_run : box36653_11_gram486_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram544_run0 :=
  box36653_11_gram544_run0_eq

def box36653_11_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram544_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
def box36653_11_gram544_left : Option (Grid 11) := box36653_11_gram544_leftRows.map Grid.ofRows
theorem box36653_11_gram544_left_eq : splitChild? row36653Orientation.signs box36653_11_gram544_run0 0 0 0 8 (149470853236539) false = box36653_11_gram544_left := by decide +kernel

def box36653_11_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram544_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
def box36653_11_gram544_right : Option (Grid 11) := box36653_11_gram544_rightRows.map Grid.ofRows
theorem box36653_11_gram544_right_eq : splitChild? row36653Orientation.signs box36653_11_gram544_run0 0 0 0 8 (149470853236539) true = box36653_11_gram544_right := by decide +kernel

theorem box36653_11_gram545_run : box36653_11_gram544_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram544_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram544_left

def box36653_11_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram544_left 0 0 5 8 (-49660330265027) false).map Grid.toRows)
def box36653_11_gram545_left : Option (Grid 11) := box36653_11_gram545_leftRows.map Grid.ofRows
theorem box36653_11_gram545_left_eq : splitChild? row36653Orientation.signs box36653_11_gram544_left 0 0 5 8 (-49660330265027) false = box36653_11_gram545_left := by decide +kernel

def box36653_11_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram544_left 0 0 5 8 (-49660330265027) true).map Grid.toRows)
def box36653_11_gram545_right : Option (Grid 11) := box36653_11_gram545_rightRows.map Grid.ofRows
theorem box36653_11_gram545_right_eq : splitChild? row36653Orientation.signs box36653_11_gram544_left 0 0 5 8 (-49660330265027) true = box36653_11_gram545_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
