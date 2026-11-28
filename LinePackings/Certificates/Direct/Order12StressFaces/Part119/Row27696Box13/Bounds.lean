module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27696_13_start : Option (Grid 12) := box27696_13_startRows.map Grid.ofRows
theorem box27696_13_start_eq : (some (angleStart row27696Pattern row27696Cuts (208959985835573, 209329421742506))) = box27696_13_start := by decide +kernel

def box27696_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_start.bind (run row27696Orientation.signs 7 0xa6957395b1846184856364818531))).map Grid.toRows)
def box27696_13_gram0_run0 : Option (Grid 12) := box27696_13_gram0_run0Rows.map Grid.ofRows
theorem box27696_13_gram0_run0_eq : (box27696_13_start.bind (run row27696Orientation.signs 7 0xa6957395b1846184856364818531)) = box27696_13_gram0_run0 := by decide +kernel

theorem box27696_13_gram0_run : box27696_13_start.bind (run row27696Orientation.signs 7 0xa6957395b1846184856364818531) = box27696_13_gram0_run0 :=
  box27696_13_gram0_run0_eq

def box27696_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram0_run0 0 0 7 11 (-109021148881935) false).map Grid.toRows)
def box27696_13_gram0_left : Option (Grid 12) := box27696_13_gram0_leftRows.map Grid.ofRows
theorem box27696_13_gram0_left_eq : splitChild? row27696Orientation.signs box27696_13_gram0_run0 0 0 7 11 (-109021148881935) false = box27696_13_gram0_left := by decide +kernel

def box27696_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram0_run0 0 0 7 11 (-109021148881935) true).map Grid.toRows)
def box27696_13_gram0_right : Option (Grid 12) := box27696_13_gram0_rightRows.map Grid.ofRows
theorem box27696_13_gram0_right_eq : splitChild? row27696Orientation.signs box27696_13_gram0_run0 0 0 7 11 (-109021148881935) true = box27696_13_gram0_right := by decide +kernel

theorem box27696_13_gram12_run : box27696_13_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_13_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_13_gram0_right

def box27696_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram0_right 0 0 6 7 (95823737067911) false).map Grid.toRows)
def box27696_13_gram12_left : Option (Grid 12) := box27696_13_gram12_leftRows.map Grid.ofRows
theorem box27696_13_gram12_left_eq : splitChild? row27696Orientation.signs box27696_13_gram0_right 0 0 6 7 (95823737067911) false = box27696_13_gram12_left := by decide +kernel

def box27696_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram0_right 0 0 6 7 (95823737067911) true).map Grid.toRows)
def box27696_13_gram12_right : Option (Grid 12) := box27696_13_gram12_rightRows.map Grid.ofRows
theorem box27696_13_gram12_right_eq : splitChild? row27696Orientation.signs box27696_13_gram0_right 0 0 6 7 (95823737067911) true = box27696_13_gram12_right := by decide +kernel

def box27696_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram12_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
def box27696_13_gram13_run0 : Option (Grid 12) := box27696_13_gram13_run0Rows.map Grid.ofRows
theorem box27696_13_gram13_run0_eq : (box27696_13_gram12_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_13_gram13_run0 := by decide +kernel

theorem box27696_13_gram13_run : box27696_13_gram12_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_13_gram13_run0 :=
  box27696_13_gram13_run0_eq

def box27696_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram13_run0 0 0 7 11 (-68899755570323) false).map Grid.toRows)
def box27696_13_gram13_left : Option (Grid 12) := box27696_13_gram13_leftRows.map Grid.ofRows
theorem box27696_13_gram13_left_eq : splitChild? row27696Orientation.signs box27696_13_gram13_run0 0 0 7 11 (-68899755570323) false = box27696_13_gram13_left := by decide +kernel

def box27696_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram13_run0 0 0 7 11 (-68899755570323) true).map Grid.toRows)
def box27696_13_gram13_right : Option (Grid 12) := box27696_13_gram13_rightRows.map Grid.ofRows
theorem box27696_13_gram13_right_eq : splitChild? row27696Orientation.signs box27696_13_gram13_run0 0 0 7 11 (-68899755570323) true = box27696_13_gram13_right := by decide +kernel

def box27696_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram13_left.bind (run row27696Orientation.signs 2 0xa8b7b397))).map Grid.toRows)
def box27696_13_gram14_run0 : Option (Grid 12) := box27696_13_gram14_run0Rows.map Grid.ofRows
theorem box27696_13_gram14_run0_eq : (box27696_13_gram13_left.bind (run row27696Orientation.signs 2 0xa8b7b397)) = box27696_13_gram14_run0 := by decide +kernel

theorem box27696_13_gram14_run : box27696_13_gram13_left.bind (run row27696Orientation.signs 2 0xa8b7b397) = box27696_13_gram14_run0 :=
  box27696_13_gram14_run0_eq

def box27696_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram14_run0 0 0 6 7 (62301049663310) false).map Grid.toRows)
def box27696_13_gram14_left : Option (Grid 12) := box27696_13_gram14_leftRows.map Grid.ofRows
theorem box27696_13_gram14_left_eq : splitChild? row27696Orientation.signs box27696_13_gram14_run0 0 0 6 7 (62301049663310) false = box27696_13_gram14_left := by decide +kernel

def box27696_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram14_run0 0 0 6 7 (62301049663310) true).map Grid.toRows)
def box27696_13_gram14_right : Option (Grid 12) := box27696_13_gram14_rightRows.map Grid.ofRows
theorem box27696_13_gram14_right_eq : splitChild? row27696Orientation.signs box27696_13_gram14_run0 0 0 6 7 (62301049663310) true = box27696_13_gram14_right := by decide +kernel

def box27696_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram14_left.bind (run row27696Orientation.signs 3 0xa395a3b8b376))).map Grid.toRows)
def box27696_13_gram15_run0 : Option (Grid 12) := box27696_13_gram15_run0Rows.map Grid.ofRows
theorem box27696_13_gram15_run0_eq : (box27696_13_gram14_left.bind (run row27696Orientation.signs 3 0xa395a3b8b376)) = box27696_13_gram15_run0 := by decide +kernel

theorem box27696_13_gram15_run : box27696_13_gram14_left.bind (run row27696Orientation.signs 3 0xa395a3b8b376) = box27696_13_gram15_run0 :=
  box27696_13_gram15_run0_eq

def box27696_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram15_run0 0 0 7 11 (-88960452226129) false).map Grid.toRows)
def box27696_13_gram15_left : Option (Grid 12) := box27696_13_gram15_leftRows.map Grid.ofRows
theorem box27696_13_gram15_left_eq : splitChild? row27696Orientation.signs box27696_13_gram15_run0 0 0 7 11 (-88960452226129) false = box27696_13_gram15_left := by decide +kernel

def box27696_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram15_run0 0 0 7 11 (-88960452226129) true).map Grid.toRows)
def box27696_13_gram15_right : Option (Grid 12) := box27696_13_gram15_rightRows.map Grid.ofRows
theorem box27696_13_gram15_right_eq : splitChild? row27696Orientation.signs box27696_13_gram15_run0 0 0 7 11 (-88960452226129) true = box27696_13_gram15_right := by decide +kernel

theorem box27696_13_gram34_run : box27696_13_gram14_right.bind (run row27696Orientation.signs 0 0x0) = box27696_13_gram14_right :=
  run_from_zero row27696Orientation.signs 0 box27696_13_gram14_right

def box27696_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram14_right 0 0 7 11 (-88960452226129) false).map Grid.toRows)
def box27696_13_gram34_left : Option (Grid 12) := box27696_13_gram34_leftRows.map Grid.ofRows
theorem box27696_13_gram34_left_eq : splitChild? row27696Orientation.signs box27696_13_gram14_right 0 0 7 11 (-88960452226129) false = box27696_13_gram34_left := by decide +kernel

def box27696_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram14_right 0 0 7 11 (-88960452226129) true).map Grid.toRows)
def box27696_13_gram34_right : Option (Grid 12) := box27696_13_gram34_rightRows.map Grid.ofRows
theorem box27696_13_gram34_right_eq : splitChild? row27696Orientation.signs box27696_13_gram14_right 0 0 7 11 (-88960452226129) true = box27696_13_gram34_right := by decide +kernel

theorem box27696_13_gram35_run : box27696_13_gram34_left.bind (run row27696Orientation.signs 0 0x0) = box27696_13_gram34_left :=
  run_from_zero row27696Orientation.signs 0 box27696_13_gram34_left

def box27696_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram34_left 0 0 6 7 (79062393365610) false).map Grid.toRows)
def box27696_13_gram35_left : Option (Grid 12) := box27696_13_gram35_leftRows.map Grid.ofRows
theorem box27696_13_gram35_left_eq : splitChild? row27696Orientation.signs box27696_13_gram34_left 0 0 6 7 (79062393365610) false = box27696_13_gram35_left := by decide +kernel

def box27696_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram34_left 0 0 6 7 (79062393365610) true).map Grid.toRows)
def box27696_13_gram35_right : Option (Grid 12) := box27696_13_gram35_rightRows.map Grid.ofRows
theorem box27696_13_gram35_right_eq : splitChild? row27696Orientation.signs box27696_13_gram34_left 0 0 6 7 (79062393365610) true = box27696_13_gram35_right := by decide +kernel

def box27696_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram34_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
def box27696_13_gram58_run0 : Option (Grid 12) := box27696_13_gram58_run0Rows.map Grid.ofRows
theorem box27696_13_gram58_run0_eq : (box27696_13_gram34_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_13_gram58_run0 := by decide +kernel

theorem box27696_13_gram58_run : box27696_13_gram34_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_13_gram58_run0 :=
  box27696_13_gram58_run0_eq

def box27696_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram58_run0 0 0 6 7 (79062393365610) false).map Grid.toRows)
def box27696_13_gram58_left : Option (Grid 12) := box27696_13_gram58_leftRows.map Grid.ofRows
theorem box27696_13_gram58_left_eq : splitChild? row27696Orientation.signs box27696_13_gram58_run0 0 0 6 7 (79062393365610) false = box27696_13_gram58_left := by decide +kernel

def box27696_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram58_run0 0 0 6 7 (79062393365610) true).map Grid.toRows)
def box27696_13_gram58_right : Option (Grid 12) := box27696_13_gram58_rightRows.map Grid.ofRows
theorem box27696_13_gram58_right_eq : splitChild? row27696Orientation.signs box27696_13_gram58_run0 0 0 6 7 (79062393365610) true = box27696_13_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
