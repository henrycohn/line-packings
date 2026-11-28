module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
def box36653_14_start : Option (Grid 11) := box36653_14_startRows.map Grid.ofRows
theorem box36653_14_start_eq : (some (angleStart row36653Pattern row36653Cuts (200235844854287, 200665709920282))) = box36653_14_start := by decide +kernel

def box36653_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_start.bind (run row36653Orientation.signs 3 0x3260603254a1))).map Grid.toRows)
def box36653_14_gram0_run0 : Option (Grid 11) := box36653_14_gram0_run0Rows.map Grid.ofRows
theorem box36653_14_gram0_run0_eq : (box36653_14_start.bind (run row36653Orientation.signs 3 0x3260603254a1)) = box36653_14_gram0_run0 := by decide +kernel

theorem box36653_14_gram0_run : box36653_14_start.bind (run row36653Orientation.signs 3 0x3260603254a1) = box36653_14_gram0_run0 :=
  box36653_14_gram0_run0_eq

def box36653_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram0_run0 0 0 0 5 (102039267064658) false).map Grid.toRows)
def box36653_14_gram0_left : Option (Grid 11) := box36653_14_gram0_leftRows.map Grid.ofRows
theorem box36653_14_gram0_left_eq : splitChild? row36653Orientation.signs box36653_14_gram0_run0 0 0 0 5 (102039267064658) false = box36653_14_gram0_left := by decide +kernel

def box36653_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram0_run0 0 0 0 5 (102039267064658) true).map Grid.toRows)
def box36653_14_gram0_right : Option (Grid 11) := box36653_14_gram0_rightRows.map Grid.ofRows
theorem box36653_14_gram0_right_eq : splitChild? row36653Orientation.signs box36653_14_gram0_run0 0 0 0 5 (102039267064658) true = box36653_14_gram0_right := by decide +kernel

def box36653_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram0_left.bind (run row36653Orientation.signs 2 0x40515320))).map Grid.toRows)
def box36653_14_gram1_run0 : Option (Grid 11) := box36653_14_gram1_run0Rows.map Grid.ofRows
theorem box36653_14_gram1_run0_eq : (box36653_14_gram0_left.bind (run row36653Orientation.signs 2 0x40515320)) = box36653_14_gram1_run0 := by decide +kernel

theorem box36653_14_gram1_run : box36653_14_gram0_left.bind (run row36653Orientation.signs 2 0x40515320) = box36653_14_gram1_run0 :=
  box36653_14_gram1_run0_eq

def box36653_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_run0 0 0 0 8 (102039267064658) false).map Grid.toRows)
def box36653_14_gram1_left : Option (Grid 11) := box36653_14_gram1_leftRows.map Grid.ofRows
theorem box36653_14_gram1_left_eq : splitChild? row36653Orientation.signs box36653_14_gram1_run0 0 0 0 8 (102039267064658) false = box36653_14_gram1_left := by decide +kernel

def box36653_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_run0 0 0 0 8 (102039267064658) true).map Grid.toRows)
def box36653_14_gram1_right : Option (Grid 11) := box36653_14_gram1_rightRows.map Grid.ofRows
theorem box36653_14_gram1_right_eq : splitChild? row36653Orientation.signs box36653_14_gram1_run0 0 0 0 8 (102039267064658) true = box36653_14_gram1_right := by decide +kernel

theorem box36653_14_gram69_run : box36653_14_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram1_right

def box36653_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_right 0 0 5 8 (-102039267064658) false).map Grid.toRows)
def box36653_14_gram69_left : Option (Grid 11) := box36653_14_gram69_leftRows.map Grid.ofRows
theorem box36653_14_gram69_left_eq : splitChild? row36653Orientation.signs box36653_14_gram1_right 0 0 5 8 (-102039267064658) false = box36653_14_gram69_left := by decide +kernel

def box36653_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_right 0 0 5 8 (-102039267064658) true).map Grid.toRows)
def box36653_14_gram69_right : Option (Grid 11) := box36653_14_gram69_rightRows.map Grid.ofRows
theorem box36653_14_gram69_right_eq : splitChild? row36653Orientation.signs box36653_14_gram1_right 0 0 5 8 (-102039267064658) true = box36653_14_gram69_right := by decide +kernel

def box36653_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_14_gram180_run0 : Option (Grid 11) := box36653_14_gram180_run0Rows.map Grid.ofRows
theorem box36653_14_gram180_run0_eq : (box36653_14_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_14_gram180_run0 := by decide +kernel

theorem box36653_14_gram180_run : box36653_14_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_14_gram180_run0 :=
  box36653_14_gram180_run0_eq

def box36653_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_run0 0 0 0 8 (102039267064658) false).map Grid.toRows)
def box36653_14_gram180_left : Option (Grid 11) := box36653_14_gram180_leftRows.map Grid.ofRows
theorem box36653_14_gram180_left_eq : splitChild? row36653Orientation.signs box36653_14_gram180_run0 0 0 0 8 (102039267064658) false = box36653_14_gram180_left := by decide +kernel

def box36653_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_run0 0 0 0 8 (102039267064658) true).map Grid.toRows)
def box36653_14_gram180_right : Option (Grid 11) := box36653_14_gram180_rightRows.map Grid.ofRows
theorem box36653_14_gram180_right_eq : splitChild? row36653Orientation.signs box36653_14_gram180_run0 0 0 0 8 (102039267064658) true = box36653_14_gram180_right := by decide +kernel

theorem box36653_14_gram181_run : box36653_14_gram180_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram180_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram180_left

def box36653_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_left 0 0 5 8 (-102039267064658) false).map Grid.toRows)
def box36653_14_gram181_left : Option (Grid 11) := box36653_14_gram181_leftRows.map Grid.ofRows
theorem box36653_14_gram181_left_eq : splitChild? row36653Orientation.signs box36653_14_gram180_left 0 0 5 8 (-102039267064658) false = box36653_14_gram181_left := by decide +kernel

def box36653_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_left 0 0 5 8 (-102039267064658) true).map Grid.toRows)
def box36653_14_gram181_right : Option (Grid 11) := box36653_14_gram181_rightRows.map Grid.ofRows
theorem box36653_14_gram181_right_eq : splitChild? row36653Orientation.signs box36653_14_gram180_left 0 0 5 8 (-102039267064658) true = box36653_14_gram181_right := by decide +kernel

theorem box36653_14_gram182_run : box36653_14_gram181_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram181_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram181_left

def box36653_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram181_left 0 0 0 5 (151352488492470) false).map Grid.toRows)
def box36653_14_gram182_left : Option (Grid 11) := box36653_14_gram182_leftRows.map Grid.ofRows
theorem box36653_14_gram182_left_eq : splitChild? row36653Orientation.signs box36653_14_gram181_left 0 0 0 5 (151352488492470) false = box36653_14_gram182_left := by decide +kernel

def box36653_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram181_left 0 0 0 5 (151352488492470) true).map Grid.toRows)
def box36653_14_gram182_right : Option (Grid 11) := box36653_14_gram182_rightRows.map Grid.ofRows
theorem box36653_14_gram182_right_eq : splitChild? row36653Orientation.signs box36653_14_gram181_left 0 0 0 5 (151352488492470) true = box36653_14_gram182_right := by decide +kernel

theorem box36653_14_gram244_run : box36653_14_gram182_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram182_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram182_right

def box36653_14_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram182_right 0 0 0 8 (52726045636846) false).map Grid.toRows)
def box36653_14_gram244_left : Option (Grid 11) := box36653_14_gram244_leftRows.map Grid.ofRows
theorem box36653_14_gram244_left_eq : splitChild? row36653Orientation.signs box36653_14_gram182_right 0 0 0 8 (52726045636846) false = box36653_14_gram244_left := by decide +kernel

def box36653_14_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram182_right 0 0 0 8 (52726045636846) true).map Grid.toRows)
def box36653_14_gram244_right : Option (Grid 11) := box36653_14_gram244_rightRows.map Grid.ofRows
theorem box36653_14_gram244_right_eq : splitChild? row36653Orientation.signs box36653_14_gram182_right 0 0 0 8 (52726045636846) true = box36653_14_gram244_right := by decide +kernel

theorem box36653_14_gram290_run : box36653_14_gram244_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram244_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram244_right

def box36653_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram244_right 0 0 5 8 (-151352488492470) false).map Grid.toRows)
def box36653_14_gram290_left : Option (Grid 11) := box36653_14_gram290_leftRows.map Grid.ofRows
theorem box36653_14_gram290_left_eq : splitChild? row36653Orientation.signs box36653_14_gram244_right 0 0 5 8 (-151352488492470) false = box36653_14_gram290_left := by decide +kernel

def box36653_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram244_right 0 0 5 8 (-151352488492470) true).map Grid.toRows)
def box36653_14_gram290_right : Option (Grid 11) := box36653_14_gram290_rightRows.map Grid.ofRows
theorem box36653_14_gram290_right_eq : splitChild? row36653Orientation.signs box36653_14_gram244_right 0 0 5 8 (-151352488492470) true = box36653_14_gram290_right := by decide +kernel

theorem box36653_14_gram296_run : box36653_14_gram290_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram290_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram290_right

def box36653_14_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram290_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
def box36653_14_gram296_left : Option (Grid 11) := box36653_14_gram296_leftRows.map Grid.ofRows
theorem box36653_14_gram296_left_eq : splitChild? row36653Orientation.signs box36653_14_gram290_right 0 0 0 5 (176009099206376) false = box36653_14_gram296_left := by decide +kernel

def box36653_14_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram290_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
def box36653_14_gram296_right : Option (Grid 11) := box36653_14_gram296_rightRows.map Grid.ofRows
theorem box36653_14_gram296_right_eq : splitChild? row36653Orientation.signs box36653_14_gram290_right 0 0 0 5 (176009099206376) true = box36653_14_gram296_right := by decide +kernel

theorem box36653_14_gram353_run : box36653_14_gram181_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram181_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram181_right

def box36653_14_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram181_right 0 0 0 5 (151352488492470) false).map Grid.toRows)
def box36653_14_gram353_left : Option (Grid 11) := box36653_14_gram353_leftRows.map Grid.ofRows
theorem box36653_14_gram353_left_eq : splitChild? row36653Orientation.signs box36653_14_gram181_right 0 0 0 5 (151352488492470) false = box36653_14_gram353_left := by decide +kernel

def box36653_14_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram181_right 0 0 0 5 (151352488492470) true).map Grid.toRows)
def box36653_14_gram353_right : Option (Grid 11) := box36653_14_gram353_rightRows.map Grid.ofRows
theorem box36653_14_gram353_right_eq : splitChild? row36653Orientation.signs box36653_14_gram181_right 0 0 0 5 (151352488492470) true = box36653_14_gram353_right := by decide +kernel

def box36653_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram353_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_14_gram391_run0 : Option (Grid 11) := box36653_14_gram391_run0Rows.map Grid.ofRows
theorem box36653_14_gram391_run0_eq : (box36653_14_gram353_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_14_gram391_run0 := by decide +kernel

theorem box36653_14_gram391_run : box36653_14_gram353_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_14_gram391_run0 :=
  box36653_14_gram391_run0_eq

def box36653_14_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_run0 0 0 0 8 (52726045636846) false).map Grid.toRows)
def box36653_14_gram391_left : Option (Grid 11) := box36653_14_gram391_leftRows.map Grid.ofRows
theorem box36653_14_gram391_left_eq : splitChild? row36653Orientation.signs box36653_14_gram391_run0 0 0 0 8 (52726045636846) false = box36653_14_gram391_left := by decide +kernel

def box36653_14_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_run0 0 0 0 8 (52726045636846) true).map Grid.toRows)
def box36653_14_gram391_right : Option (Grid 11) := box36653_14_gram391_rightRows.map Grid.ofRows
theorem box36653_14_gram391_right_eq : splitChild? row36653Orientation.signs box36653_14_gram391_run0 0 0 0 8 (52726045636846) true = box36653_14_gram391_right := by decide +kernel

theorem box36653_14_gram419_run : box36653_14_gram391_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram391_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram391_right

def box36653_14_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_right 0 0 5 8 (-52726045636846) false).map Grid.toRows)
def box36653_14_gram419_left : Option (Grid 11) := box36653_14_gram419_leftRows.map Grid.ofRows
theorem box36653_14_gram419_left_eq : splitChild? row36653Orientation.signs box36653_14_gram391_right 0 0 5 8 (-52726045636846) false = box36653_14_gram419_left := by decide +kernel

def box36653_14_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_right 0 0 5 8 (-52726045636846) true).map Grid.toRows)
def box36653_14_gram419_right : Option (Grid 11) := box36653_14_gram419_rightRows.map Grid.ofRows
theorem box36653_14_gram419_right_eq : splitChild? row36653Orientation.signs box36653_14_gram391_right 0 0 5 8 (-52726045636846) true = box36653_14_gram419_right := by decide +kernel

theorem box36653_14_gram420_run : box36653_14_gram419_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram419_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram419_left

def box36653_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram419_left 0 0 0 5 (176009099206376) false).map Grid.toRows)
def box36653_14_gram420_left : Option (Grid 11) := box36653_14_gram420_leftRows.map Grid.ofRows
theorem box36653_14_gram420_left_eq : splitChild? row36653Orientation.signs box36653_14_gram419_left 0 0 0 5 (176009099206376) false = box36653_14_gram420_left := by decide +kernel

def box36653_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram419_left 0 0 0 5 (176009099206376) true).map Grid.toRows)
def box36653_14_gram420_right : Option (Grid 11) := box36653_14_gram420_rightRows.map Grid.ofRows
theorem box36653_14_gram420_right_eq : splitChild? row36653Orientation.signs box36653_14_gram419_left 0 0 0 5 (176009099206376) true = box36653_14_gram420_right := by decide +kernel

theorem box36653_14_gram498_run : box36653_14_gram180_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram180_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram180_right

def box36653_14_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_right 0 0 5 8 (-102039267064658) false).map Grid.toRows)
def box36653_14_gram498_left : Option (Grid 11) := box36653_14_gram498_leftRows.map Grid.ofRows
theorem box36653_14_gram498_left_eq : splitChild? row36653Orientation.signs box36653_14_gram180_right 0 0 5 8 (-102039267064658) false = box36653_14_gram498_left := by decide +kernel

def box36653_14_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram180_right 0 0 5 8 (-102039267064658) true).map Grid.toRows)
def box36653_14_gram498_right : Option (Grid 11) := box36653_14_gram498_rightRows.map Grid.ofRows
theorem box36653_14_gram498_right_eq : splitChild? row36653Orientation.signs box36653_14_gram180_right 0 0 5 8 (-102039267064658) true = box36653_14_gram498_right := by decide +kernel

theorem box36653_14_gram499_run : box36653_14_gram498_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram498_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram498_left

def box36653_14_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram498_left 0 0 0 5 (151352488492470) false).map Grid.toRows)
def box36653_14_gram499_left : Option (Grid 11) := box36653_14_gram499_leftRows.map Grid.ofRows
theorem box36653_14_gram499_left_eq : splitChild? row36653Orientation.signs box36653_14_gram498_left 0 0 0 5 (151352488492470) false = box36653_14_gram499_left := by decide +kernel

def box36653_14_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram498_left 0 0 0 5 (151352488492470) true).map Grid.toRows)
def box36653_14_gram499_right : Option (Grid 11) := box36653_14_gram499_rightRows.map Grid.ofRows
theorem box36653_14_gram499_right_eq : splitChild? row36653Orientation.signs box36653_14_gram498_left 0 0 0 5 (151352488492470) true = box36653_14_gram499_right := by decide +kernel

theorem box36653_14_gram560_run : box36653_14_gram498_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram498_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram498_right

def box36653_14_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram498_right 0 0 0 5 (151352488492470) false).map Grid.toRows)
def box36653_14_gram560_left : Option (Grid 11) := box36653_14_gram560_leftRows.map Grid.ofRows
theorem box36653_14_gram560_left_eq : splitChild? row36653Orientation.signs box36653_14_gram498_right 0 0 0 5 (151352488492470) false = box36653_14_gram560_left := by decide +kernel

def box36653_14_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram498_right 0 0 0 5 (151352488492470) true).map Grid.toRows)
def box36653_14_gram560_right : Option (Grid 11) := box36653_14_gram560_rightRows.map Grid.ofRows
theorem box36653_14_gram560_right_eq : splitChild? row36653Orientation.signs box36653_14_gram498_right 0 0 0 5 (151352488492470) true = box36653_14_gram560_right := by decide +kernel

def box36653_14_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram560_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
def box36653_14_gram561_run0 : Option (Grid 11) := box36653_14_gram561_run0Rows.map Grid.ofRows
theorem box36653_14_gram561_run0_eq : (box36653_14_gram560_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_14_gram561_run0 := by decide +kernel

theorem box36653_14_gram561_run : box36653_14_gram560_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_14_gram561_run0 :=
  box36653_14_gram561_run0_eq

def box36653_14_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram561_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
def box36653_14_gram561_left : Option (Grid 11) := box36653_14_gram561_leftRows.map Grid.ofRows
theorem box36653_14_gram561_left_eq : splitChild? row36653Orientation.signs box36653_14_gram561_run0 0 0 0 8 (151352488492470) false = box36653_14_gram561_left := by decide +kernel

def box36653_14_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram561_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
def box36653_14_gram561_right : Option (Grid 11) := box36653_14_gram561_rightRows.map Grid.ofRows
theorem box36653_14_gram561_right_eq : splitChild? row36653Orientation.signs box36653_14_gram561_run0 0 0 0 8 (151352488492470) true = box36653_14_gram561_right := by decide +kernel

def box36653_14_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram560_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_14_gram630_run0 : Option (Grid 11) := box36653_14_gram630_run0Rows.map Grid.ofRows
theorem box36653_14_gram630_run0_eq : (box36653_14_gram560_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_14_gram630_run0 := by decide +kernel

theorem box36653_14_gram630_run : box36653_14_gram560_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_14_gram630_run0 :=
  box36653_14_gram630_run0_eq

def box36653_14_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram630_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
def box36653_14_gram630_left : Option (Grid 11) := box36653_14_gram630_leftRows.map Grid.ofRows
theorem box36653_14_gram630_left_eq : splitChild? row36653Orientation.signs box36653_14_gram630_run0 0 0 0 8 (151352488492470) false = box36653_14_gram630_left := by decide +kernel

def box36653_14_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram630_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
def box36653_14_gram630_right : Option (Grid 11) := box36653_14_gram630_rightRows.map Grid.ofRows
theorem box36653_14_gram630_right_eq : splitChild? row36653Orientation.signs box36653_14_gram630_run0 0 0 0 8 (151352488492470) true = box36653_14_gram630_right := by decide +kernel

theorem box36653_14_gram631_run : box36653_14_gram630_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram630_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram630_left

def box36653_14_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram630_left 0 0 5 8 (-52726045636846) false).map Grid.toRows)
def box36653_14_gram631_left : Option (Grid 11) := box36653_14_gram631_leftRows.map Grid.ofRows
theorem box36653_14_gram631_left_eq : splitChild? row36653Orientation.signs box36653_14_gram630_left 0 0 5 8 (-52726045636846) false = box36653_14_gram631_left := by decide +kernel

def box36653_14_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram630_left 0 0 5 8 (-52726045636846) true).map Grid.toRows)
def box36653_14_gram631_right : Option (Grid 11) := box36653_14_gram631_rightRows.map Grid.ofRows
theorem box36653_14_gram631_right_eq : splitChild? row36653Orientation.signs box36653_14_gram630_left 0 0 5 8 (-52726045636846) true = box36653_14_gram631_right := by decide +kernel

theorem box36653_14_gram632_run : box36653_14_gram631_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram631_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram631_left

def box36653_14_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram631_left 0 0 0 5 (176009099206376) false).map Grid.toRows)
def box36653_14_gram632_left : Option (Grid 11) := box36653_14_gram632_leftRows.map Grid.ofRows
theorem box36653_14_gram632_left_eq : splitChild? row36653Orientation.signs box36653_14_gram631_left 0 0 0 5 (176009099206376) false = box36653_14_gram632_left := by decide +kernel

def box36653_14_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram631_left 0 0 0 5 (176009099206376) true).map Grid.toRows)
def box36653_14_gram632_right : Option (Grid 11) := box36653_14_gram632_rightRows.map Grid.ofRows
theorem box36653_14_gram632_right_eq : splitChild? row36653Orientation.signs box36653_14_gram631_left 0 0 0 5 (176009099206376) true = box36653_14_gram632_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
