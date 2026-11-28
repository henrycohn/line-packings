module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27758_12_start : Option (Grid 12) := box27758_12_startRows.map Grid.ofRows
theorem box27758_12_start_eq : (some (angleStart row27758Pattern row27758Cuts (208221114021707, 208590549928640))) = box27758_12_start := by decide +kernel

def box27758_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_start.bind (run row27758Orientation.signs 3 0xb39891538531))).map Grid.toRows)
def box27758_12_gram0_run0 : Option (Grid 12) := box27758_12_gram0_run0Rows.map Grid.ofRows
theorem box27758_12_gram0_run0_eq : (box27758_12_start.bind (run row27758Orientation.signs 3 0xb39891538531)) = box27758_12_gram0_run0 := by decide +kernel

theorem box27758_12_gram0_run : box27758_12_start.bind (run row27758Orientation.signs 3 0xb39891538531) = box27758_12_gram0_run0 :=
  box27758_12_gram0_run0_eq

def box27758_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_run0 0 0 4 6 (-119621583717204) false).map Grid.toRows)
def box27758_12_gram0_left : Option (Grid 12) := box27758_12_gram0_leftRows.map Grid.ofRows
theorem box27758_12_gram0_left_eq : splitChild? row27758Orientation.signs box27758_12_gram0_run0 0 0 4 6 (-119621583717204) false = box27758_12_gram0_left := by decide +kernel

def box27758_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_run0 0 0 4 6 (-119621583717204) true).map Grid.toRows)
def box27758_12_gram0_right : Option (Grid 12) := box27758_12_gram0_rightRows.map Grid.ofRows
theorem box27758_12_gram0_right_eq : splitChild? row27758Orientation.signs box27758_12_gram0_run0 0 0 4 6 (-119621583717204) true = box27758_12_gram0_right := by decide +kernel

theorem box27758_12_gram34_run : box27758_12_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram0_right

def box27758_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_right 0 0 1 9 (131919912123289) false).map Grid.toRows)
def box27758_12_gram34_left : Option (Grid 12) := box27758_12_gram34_leftRows.map Grid.ofRows
theorem box27758_12_gram34_left_eq : splitChild? row27758Orientation.signs box27758_12_gram0_right 0 0 1 9 (131919912123289) false = box27758_12_gram34_left := by decide +kernel

def box27758_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_right 0 0 1 9 (131919912123289) true).map Grid.toRows)
def box27758_12_gram34_right : Option (Grid 12) := box27758_12_gram34_rightRows.map Grid.ofRows
theorem box27758_12_gram34_right_eq : splitChild? row27758Orientation.signs box27758_12_gram0_right 0 0 1 9 (131919912123289) true = box27758_12_gram34_right := by decide +kernel

theorem box27758_12_gram35_run : box27758_12_gram34_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram34_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram34_left

def box27758_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram34_left 0 0 4 6 (-75137100611486) false).map Grid.toRows)
def box27758_12_gram35_left : Option (Grid 12) := box27758_12_gram35_leftRows.map Grid.ofRows
theorem box27758_12_gram35_left_eq : splitChild? row27758Orientation.signs box27758_12_gram34_left 0 0 4 6 (-75137100611486) false = box27758_12_gram35_left := by decide +kernel

def box27758_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram34_left 0 0 4 6 (-75137100611486) true).map Grid.toRows)
def box27758_12_gram35_right : Option (Grid 12) := box27758_12_gram35_rightRows.map Grid.ofRows
theorem box27758_12_gram35_right_eq : splitChild? row27758Orientation.signs box27758_12_gram34_left 0 0 4 6 (-75137100611486) true = box27758_12_gram35_right := by decide +kernel

theorem box27758_12_gram94_run : box27758_12_gram34_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram34_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram34_right

def box27758_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram34_right 0 0 4 6 (-75137100611486) false).map Grid.toRows)
def box27758_12_gram94_left : Option (Grid 12) := box27758_12_gram94_leftRows.map Grid.ofRows
theorem box27758_12_gram94_left_eq : splitChild? row27758Orientation.signs box27758_12_gram34_right 0 0 4 6 (-75137100611486) false = box27758_12_gram94_left := by decide +kernel

def box27758_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram34_right 0 0 4 6 (-75137100611486) true).map Grid.toRows)
def box27758_12_gram94_right : Option (Grid 12) := box27758_12_gram94_rightRows.map Grid.ofRows
theorem box27758_12_gram94_right_eq : splitChild? row27758Orientation.signs box27758_12_gram34_right 0 0 4 6 (-75137100611486) true = box27758_12_gram94_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
