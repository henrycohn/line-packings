module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
def box36647_4_start : Option (Grid 11) := box36647_4_startRows.map Grid.ofRows
theorem box36647_4_start_eq : (some (angleStart row36647Pattern row36647Cuts (195937194194333, 196367059260328))) = box36647_4_start := by decide +kernel

def box36647_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_start.bind (run row36647Orientation.signs 2 0x92763270))).map Grid.toRows)
def box36647_4_gram0_run0 : Option (Grid 11) := box36647_4_gram0_run0Rows.map Grid.ofRows
theorem box36647_4_gram0_run0_eq : (box36647_4_start.bind (run row36647Orientation.signs 2 0x92763270)) = box36647_4_gram0_run0 := by decide +kernel

theorem box36647_4_gram0_run : box36647_4_start.bind (run row36647Orientation.signs 2 0x92763270) = box36647_4_gram0_run0 :=
  box36647_4_gram0_run0_eq

def box36647_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram0_run0 0 0 4 5 (93839636603959) false).map Grid.toRows)
def box36647_4_gram0_left : Option (Grid 11) := box36647_4_gram0_leftRows.map Grid.ofRows
theorem box36647_4_gram0_left_eq : splitChild? row36647Orientation.signs box36647_4_gram0_run0 0 0 4 5 (93839636603959) false = box36647_4_gram0_left := by decide +kernel

def box36647_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram0_run0 0 0 4 5 (93839636603959) true).map Grid.toRows)
def box36647_4_gram0_right : Option (Grid 11) := box36647_4_gram0_rightRows.map Grid.ofRows
theorem box36647_4_gram0_right_eq : splitChild? row36647Orientation.signs box36647_4_gram0_run0 0 0 4 5 (93839636603959) true = box36647_4_gram0_right := by decide +kernel

theorem box36647_4_gram1_run : box36647_4_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram0_left

def box36647_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram0_left 0 0 4 6 (-93839636603959) false).map Grid.toRows)
def box36647_4_gram1_left : Option (Grid 11) := box36647_4_gram1_leftRows.map Grid.ofRows
theorem box36647_4_gram1_left_eq : splitChild? row36647Orientation.signs box36647_4_gram0_left 0 0 4 6 (-93839636603959) false = box36647_4_gram1_left := by decide +kernel

def box36647_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram0_left 0 0 4 6 (-93839636603959) true).map Grid.toRows)
def box36647_4_gram1_right : Option (Grid 11) := box36647_4_gram1_rightRows.map Grid.ofRows
theorem box36647_4_gram1_right_eq : splitChild? row36647Orientation.signs box36647_4_gram0_left 0 0 4 6 (-93839636603959) true = box36647_4_gram1_right := by decide +kernel

theorem box36647_4_gram2_run : box36647_4_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram1_left

def box36647_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram1_left 0 0 5 6 (93839636603959) false).map Grid.toRows)
def box36647_4_gram2_left : Option (Grid 11) := box36647_4_gram2_leftRows.map Grid.ofRows
theorem box36647_4_gram2_left_eq : splitChild? row36647Orientation.signs box36647_4_gram1_left 0 0 5 6 (93839636603959) false = box36647_4_gram2_left := by decide +kernel

def box36647_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram1_left 0 0 5 6 (93839636603959) true).map Grid.toRows)
def box36647_4_gram2_right : Option (Grid 11) := box36647_4_gram2_rightRows.map Grid.ofRows
theorem box36647_4_gram2_right_eq : splitChild? row36647Orientation.signs box36647_4_gram1_left 0 0 5 6 (93839636603959) true = box36647_4_gram2_right := by decide +kernel

def box36647_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_4_gram3_run0 : Option (Grid 11) := box36647_4_gram3_run0Rows.map Grid.ofRows
theorem box36647_4_gram3_run0_eq : (box36647_4_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_4_gram3_run0 := by decide +kernel

theorem box36647_4_gram3_run : box36647_4_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_4_gram3_run0 :=
  box36647_4_gram3_run0_eq

def box36647_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram3_run0 0 0 4 5 (42575925275774) false).map Grid.toRows)
def box36647_4_gram3_left : Option (Grid 11) := box36647_4_gram3_leftRows.map Grid.ofRows
theorem box36647_4_gram3_left_eq : splitChild? row36647Orientation.signs box36647_4_gram3_run0 0 0 4 5 (42575925275774) false = box36647_4_gram3_left := by decide +kernel

def box36647_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram3_run0 0 0 4 5 (42575925275774) true).map Grid.toRows)
def box36647_4_gram3_right : Option (Grid 11) := box36647_4_gram3_rightRows.map Grid.ofRows
theorem box36647_4_gram3_right_eq : splitChild? row36647Orientation.signs box36647_4_gram3_run0 0 0 4 5 (42575925275774) true = box36647_4_gram3_right := by decide +kernel

def box36647_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_4_gram4_run0 : Option (Grid 11) := box36647_4_gram4_run0Rows.map Grid.ofRows
theorem box36647_4_gram4_run0_eq : (box36647_4_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram4_run0 := by decide +kernel

theorem box36647_4_gram4_run : box36647_4_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram4_run0 :=
  box36647_4_gram4_run0_eq

def box36647_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram4_run0 0 0 4 6 (-145103347932144) false).map Grid.toRows)
def box36647_4_gram4_left : Option (Grid 11) := box36647_4_gram4_leftRows.map Grid.ofRows
theorem box36647_4_gram4_left_eq : splitChild? row36647Orientation.signs box36647_4_gram4_run0 0 0 4 6 (-145103347932144) false = box36647_4_gram4_left := by decide +kernel

def box36647_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram4_run0 0 0 4 6 (-145103347932144) true).map Grid.toRows)
def box36647_4_gram4_right : Option (Grid 11) := box36647_4_gram4_rightRows.map Grid.ofRows
theorem box36647_4_gram4_right_eq : splitChild? row36647Orientation.signs box36647_4_gram4_run0 0 0 4 6 (-145103347932144) true = box36647_4_gram4_right := by decide +kernel

theorem box36647_4_gram82_run : box36647_4_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram2_right

def box36647_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram2_right 0 0 4 5 (42575925275774) false).map Grid.toRows)
def box36647_4_gram82_left : Option (Grid 11) := box36647_4_gram82_leftRows.map Grid.ofRows
theorem box36647_4_gram82_left_eq : splitChild? row36647Orientation.signs box36647_4_gram2_right 0 0 4 5 (42575925275774) false = box36647_4_gram82_left := by decide +kernel

def box36647_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram2_right 0 0 4 5 (42575925275774) true).map Grid.toRows)
def box36647_4_gram82_right : Option (Grid 11) := box36647_4_gram82_rightRows.map Grid.ofRows
theorem box36647_4_gram82_right_eq : splitChild? row36647Orientation.signs box36647_4_gram2_right 0 0 4 5 (42575925275774) true = box36647_4_gram82_right := by decide +kernel

def box36647_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram82_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_4_gram83_run0 : Option (Grid 11) := box36647_4_gram83_run0Rows.map Grid.ofRows
theorem box36647_4_gram83_run0_eq : (box36647_4_gram82_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_4_gram83_run0 := by decide +kernel

theorem box36647_4_gram83_run : box36647_4_gram82_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_4_gram83_run0 :=
  box36647_4_gram83_run0_eq

def box36647_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram83_run0 0 0 4 6 (-145103347932144) false).map Grid.toRows)
def box36647_4_gram83_left : Option (Grid 11) := box36647_4_gram83_leftRows.map Grid.ofRows
theorem box36647_4_gram83_left_eq : splitChild? row36647Orientation.signs box36647_4_gram83_run0 0 0 4 6 (-145103347932144) false = box36647_4_gram83_left := by decide +kernel

def box36647_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram83_run0 0 0 4 6 (-145103347932144) true).map Grid.toRows)
def box36647_4_gram83_right : Option (Grid 11) := box36647_4_gram83_rightRows.map Grid.ofRows
theorem box36647_4_gram83_right_eq : splitChild? row36647Orientation.signs box36647_4_gram83_run0 0 0 4 6 (-145103347932144) true = box36647_4_gram83_right := by decide +kernel

def box36647_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram83_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_4_gram84_run0 : Option (Grid 11) := box36647_4_gram84_run0Rows.map Grid.ofRows
theorem box36647_4_gram84_run0_eq : (box36647_4_gram83_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_4_gram84_run0 := by decide +kernel

theorem box36647_4_gram84_run : box36647_4_gram83_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_4_gram84_run0 :=
  box36647_4_gram84_run0_eq

def box36647_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram84_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
def box36647_4_gram84_left : Option (Grid 11) := box36647_4_gram84_leftRows.map Grid.ofRows
theorem box36647_4_gram84_left_eq : splitChild? row36647Orientation.signs box36647_4_gram84_run0 0 0 5 6 (145103347932143) false = box36647_4_gram84_left := by decide +kernel

def box36647_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram84_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
def box36647_4_gram84_right : Option (Grid 11) := box36647_4_gram84_rightRows.map Grid.ofRows
theorem box36647_4_gram84_right_eq : splitChild? row36647Orientation.signs box36647_4_gram84_run0 0 0 5 6 (145103347932143) true = box36647_4_gram84_right := by decide +kernel

def box36647_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram84_right.bind (run row36647Orientation.signs 8 0x5062605250626052506260529276506276526052))).map Grid.toRows)
def box36647_4_gram120_run0 : Option (Grid 11) := box36647_4_gram120_run0Rows.map Grid.ofRows
theorem box36647_4_gram120_run0_eq : (box36647_4_gram84_right.bind (run row36647Orientation.signs 8 0x5062605250626052506260529276506276526052)) = box36647_4_gram120_run0 := by decide +kernel

def box36647_4_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram120_run0.bind (run row36647Orientation.signs 2 0x50626052))).map Grid.toRows)
def box36647_4_gram120_run8 : Option (Grid 11) := box36647_4_gram120_run8Rows.map Grid.ofRows
theorem box36647_4_gram120_run8_eq : (box36647_4_gram120_run0.bind (run row36647Orientation.signs 2 0x50626052)) = box36647_4_gram120_run8 := by decide +kernel

theorem box36647_4_gram120_run : box36647_4_gram84_right.bind (run row36647Orientation.signs 10 0x5062605250626052506260529276506276526052) = box36647_4_gram120_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x5062605250626052506260529276506276526052 box36647_4_gram120_run0_eq (box36647_4_gram120_run8_eq)

def box36647_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram120_run8 0 0 5 6 (170735203596235) false).map Grid.toRows)
def box36647_4_gram120_left : Option (Grid 11) := box36647_4_gram120_leftRows.map Grid.ofRows
theorem box36647_4_gram120_left_eq : splitChild? row36647Orientation.signs box36647_4_gram120_run8 0 0 5 6 (170735203596235) false = box36647_4_gram120_left := by decide +kernel

def box36647_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram120_run8 0 0 5 6 (170735203596235) true).map Grid.toRows)
def box36647_4_gram120_right : Option (Grid 11) := box36647_4_gram120_rightRows.map Grid.ofRows
theorem box36647_4_gram120_right_eq : splitChild? row36647Orientation.signs box36647_4_gram120_run8 0 0 5 6 (170735203596235) true = box36647_4_gram120_right := by decide +kernel

theorem box36647_4_gram208_run : box36647_4_gram82_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram82_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram82_right

def box36647_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram82_right 0 0 4 6 (-145103347932144) false).map Grid.toRows)
def box36647_4_gram208_left : Option (Grid 11) := box36647_4_gram208_leftRows.map Grid.ofRows
theorem box36647_4_gram208_left_eq : splitChild? row36647Orientation.signs box36647_4_gram82_right 0 0 4 6 (-145103347932144) false = box36647_4_gram208_left := by decide +kernel

def box36647_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram82_right 0 0 4 6 (-145103347932144) true).map Grid.toRows)
def box36647_4_gram208_right : Option (Grid 11) := box36647_4_gram208_rightRows.map Grid.ofRows
theorem box36647_4_gram208_right_eq : splitChild? row36647Orientation.signs box36647_4_gram82_right 0 0 4 6 (-145103347932144) true = box36647_4_gram208_right := by decide +kernel

def box36647_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram208_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_4_gram209_run0 : Option (Grid 11) := box36647_4_gram209_run0Rows.map Grid.ofRows
theorem box36647_4_gram209_run0_eq : (box36647_4_gram208_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_4_gram209_run0 := by decide +kernel

theorem box36647_4_gram209_run : box36647_4_gram208_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_4_gram209_run0 :=
  box36647_4_gram209_run0_eq

def box36647_4_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram209_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
def box36647_4_gram209_left : Option (Grid 11) := box36647_4_gram209_leftRows.map Grid.ofRows
theorem box36647_4_gram209_left_eq : splitChild? row36647Orientation.signs box36647_4_gram209_run0 0 0 5 6 (145103347932143) false = box36647_4_gram209_left := by decide +kernel

def box36647_4_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram209_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
def box36647_4_gram209_right : Option (Grid 11) := box36647_4_gram209_rightRows.map Grid.ofRows
theorem box36647_4_gram209_right_eq : splitChild? row36647Orientation.signs box36647_4_gram209_run0 0 0 5 6 (145103347932143) true = box36647_4_gram209_right := by decide +kernel

theorem box36647_4_gram210_run : box36647_4_gram209_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram209_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram209_left

def box36647_4_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram209_left 0 0 4 5 (68207780939866) false).map Grid.toRows)
def box36647_4_gram210_left : Option (Grid 11) := box36647_4_gram210_leftRows.map Grid.ofRows
theorem box36647_4_gram210_left_eq : splitChild? row36647Orientation.signs box36647_4_gram209_left 0 0 4 5 (68207780939866) false = box36647_4_gram210_left := by decide +kernel

def box36647_4_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram209_left 0 0 4 5 (68207780939866) true).map Grid.toRows)
def box36647_4_gram210_right : Option (Grid 11) := box36647_4_gram210_rightRows.map Grid.ofRows
theorem box36647_4_gram210_right_eq : splitChild? row36647Orientation.signs box36647_4_gram209_left 0 0 4 5 (68207780939866) true = box36647_4_gram210_right := by decide +kernel

def box36647_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_4_gram312_run0 : Option (Grid 11) := box36647_4_gram312_run0Rows.map Grid.ofRows
theorem box36647_4_gram312_run0_eq : (box36647_4_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_4_gram312_run0 := by decide +kernel

theorem box36647_4_gram312_run : box36647_4_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_4_gram312_run0 :=
  box36647_4_gram312_run0_eq

def box36647_4_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_run0 0 0 4 6 (-93839636603959) false).map Grid.toRows)
def box36647_4_gram312_left : Option (Grid 11) := box36647_4_gram312_leftRows.map Grid.ofRows
theorem box36647_4_gram312_left_eq : splitChild? row36647Orientation.signs box36647_4_gram312_run0 0 0 4 6 (-93839636603959) false = box36647_4_gram312_left := by decide +kernel

def box36647_4_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_run0 0 0 4 6 (-93839636603959) true).map Grid.toRows)
def box36647_4_gram312_right : Option (Grid 11) := box36647_4_gram312_rightRows.map Grid.ofRows
theorem box36647_4_gram312_right_eq : splitChild? row36647Orientation.signs box36647_4_gram312_run0 0 0 4 6 (-93839636603959) true = box36647_4_gram312_right := by decide +kernel

theorem box36647_4_gram313_run : box36647_4_gram312_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram312_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram312_left

def box36647_4_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_left 0 0 5 6 (93839636603959) false).map Grid.toRows)
def box36647_4_gram313_left : Option (Grid 11) := box36647_4_gram313_leftRows.map Grid.ofRows
theorem box36647_4_gram313_left_eq : splitChild? row36647Orientation.signs box36647_4_gram312_left 0 0 5 6 (93839636603959) false = box36647_4_gram313_left := by decide +kernel

def box36647_4_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_left 0 0 5 6 (93839636603959) true).map Grid.toRows)
def box36647_4_gram313_right : Option (Grid 11) := box36647_4_gram313_rightRows.map Grid.ofRows
theorem box36647_4_gram313_right_eq : splitChild? row36647Orientation.signs box36647_4_gram312_left 0 0 5 6 (93839636603959) true = box36647_4_gram313_right := by decide +kernel

theorem box36647_4_gram314_run : box36647_4_gram313_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram313_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram313_left

def box36647_4_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram313_left 0 0 4 5 (145103347932143) false).map Grid.toRows)
def box36647_4_gram314_left : Option (Grid 11) := box36647_4_gram314_leftRows.map Grid.ofRows
theorem box36647_4_gram314_left_eq : splitChild? row36647Orientation.signs box36647_4_gram313_left 0 0 4 5 (145103347932143) false = box36647_4_gram314_left := by decide +kernel

def box36647_4_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram313_left 0 0 4 5 (145103347932143) true).map Grid.toRows)
def box36647_4_gram314_right : Option (Grid 11) := box36647_4_gram314_rightRows.map Grid.ofRows
theorem box36647_4_gram314_right_eq : splitChild? row36647Orientation.signs box36647_4_gram313_left 0 0 4 5 (145103347932143) true = box36647_4_gram314_right := by decide +kernel

theorem box36647_4_gram391_run : box36647_4_gram313_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram313_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram313_right

def box36647_4_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram313_right 0 0 4 5 (145103347932143) false).map Grid.toRows)
def box36647_4_gram391_left : Option (Grid 11) := box36647_4_gram391_leftRows.map Grid.ofRows
theorem box36647_4_gram391_left_eq : splitChild? row36647Orientation.signs box36647_4_gram313_right 0 0 4 5 (145103347932143) false = box36647_4_gram391_left := by decide +kernel

def box36647_4_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram313_right 0 0 4 5 (145103347932143) true).map Grid.toRows)
def box36647_4_gram391_right : Option (Grid 11) := box36647_4_gram391_rightRows.map Grid.ofRows
theorem box36647_4_gram391_right_eq : splitChild? row36647Orientation.signs box36647_4_gram313_right 0 0 4 5 (145103347932143) true = box36647_4_gram391_right := by decide +kernel

theorem box36647_4_gram392_run : box36647_4_gram391_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram391_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram391_left

def box36647_4_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram391_left 0 0 4 6 (-145103347932144) false).map Grid.toRows)
def box36647_4_gram392_left : Option (Grid 11) := box36647_4_gram392_leftRows.map Grid.ofRows
theorem box36647_4_gram392_left_eq : splitChild? row36647Orientation.signs box36647_4_gram391_left 0 0 4 6 (-145103347932144) false = box36647_4_gram392_left := by decide +kernel

def box36647_4_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram391_left 0 0 4 6 (-145103347932144) true).map Grid.toRows)
def box36647_4_gram392_right : Option (Grid 11) := box36647_4_gram392_rightRows.map Grid.ofRows
theorem box36647_4_gram392_right_eq : splitChild? row36647Orientation.signs box36647_4_gram391_left 0 0 4 6 (-145103347932144) true = box36647_4_gram392_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
