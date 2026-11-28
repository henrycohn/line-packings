module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27785_12_start : Option (Grid 12) := box27785_12_startRows.map Grid.ofRows
theorem box27785_12_start_eq : (some (angleStart row27785Pattern row27785Cuts (208221114021707, 208590549928640))) = box27785_12_start := by decide +kernel

def box27785_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_start.bind (run row27785Orientation.signs 8 0x213076b23210b27676b2843082714390))).map Grid.toRows)
def box27785_12_gram0_run0 : Option (Grid 12) := box27785_12_gram0_run0Rows.map Grid.ofRows
theorem box27785_12_gram0_run0_eq : (box27785_12_start.bind (run row27785Orientation.signs 8 0x213076b23210b27676b2843082714390)) = box27785_12_gram0_run0 := by decide +kernel

theorem box27785_12_gram0_run : box27785_12_start.bind (run row27785Orientation.signs 8 0x213076b23210b27676b2843082714390) = box27785_12_gram0_run0 :=
  box27785_12_gram0_run0_eq

def box27785_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram0_run0 0 0 4 8 (-108927620213172) false).map Grid.toRows)
def box27785_12_gram0_left : Option (Grid 12) := box27785_12_gram0_leftRows.map Grid.ofRows
theorem box27785_12_gram0_left_eq : splitChild? row27785Orientation.signs box27785_12_gram0_run0 0 0 4 8 (-108927620213172) false = box27785_12_gram0_left := by decide +kernel

def box27785_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram0_run0 0 0 4 8 (-108927620213172) true).map Grid.toRows)
def box27785_12_gram0_right : Option (Grid 12) := box27785_12_gram0_rightRows.map Grid.ofRows
theorem box27785_12_gram0_right_eq : splitChild? row27785Orientation.signs box27785_12_gram0_run0 0 0 4 8 (-108927620213172) true = box27785_12_gram0_right := by decide +kernel

theorem box27785_12_gram10_run : box27785_12_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_12_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_12_gram0_right

def box27785_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram0_right 0 0 3 4 (125346012889817) false).map Grid.toRows)
def box27785_12_gram10_left : Option (Grid 12) := box27785_12_gram10_leftRows.map Grid.ofRows
theorem box27785_12_gram10_left_eq : splitChild? row27785Orientation.signs box27785_12_gram0_right 0 0 3 4 (125346012889817) false = box27785_12_gram10_left := by decide +kernel

def box27785_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram0_right 0 0 3 4 (125346012889817) true).map Grid.toRows)
def box27785_12_gram10_right : Option (Grid 12) := box27785_12_gram10_rightRows.map Grid.ofRows
theorem box27785_12_gram10_right_eq : splitChild? row27785Orientation.signs box27785_12_gram0_right 0 0 3 4 (125346012889817) true = box27785_12_gram10_right := by decide +kernel

theorem box27785_12_gram11_run : box27785_12_gram10_left.bind (run row27785Orientation.signs 0 0x0) = box27785_12_gram10_left :=
  run_from_zero row27785Orientation.signs 0 box27785_12_gram10_left

def box27785_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram10_left 0 0 4 8 (-67757890848815) false).map Grid.toRows)
def box27785_12_gram11_left : Option (Grid 12) := box27785_12_gram11_leftRows.map Grid.ofRows
theorem box27785_12_gram11_left_eq : splitChild? row27785Orientation.signs box27785_12_gram10_left 0 0 4 8 (-67757890848815) false = box27785_12_gram11_left := by decide +kernel

def box27785_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram10_left 0 0 4 8 (-67757890848815) true).map Grid.toRows)
def box27785_12_gram11_right : Option (Grid 12) := box27785_12_gram11_rightRows.map Grid.ofRows
theorem box27785_12_gram11_right_eq : splitChild? row27785Orientation.signs box27785_12_gram10_left 0 0 4 8 (-67757890848815) true = box27785_12_gram11_right := by decide +kernel

theorem box27785_12_gram12_run : box27785_12_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_12_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_12_gram11_left

def box27785_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram11_left 0 0 3 4 (87594115504502) false).map Grid.toRows)
def box27785_12_gram12_left : Option (Grid 12) := box27785_12_gram12_leftRows.map Grid.ofRows
theorem box27785_12_gram12_left_eq : splitChild? row27785Orientation.signs box27785_12_gram11_left 0 0 3 4 (87594115504502) false = box27785_12_gram12_left := by decide +kernel

def box27785_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram11_left 0 0 3 4 (87594115504502) true).map Grid.toRows)
def box27785_12_gram12_right : Option (Grid 12) := box27785_12_gram12_rightRows.map Grid.ofRows
theorem box27785_12_gram12_right_eq : splitChild? row27785Orientation.signs box27785_12_gram11_left 0 0 3 4 (87594115504502) true = box27785_12_gram12_right := by decide +kernel

def box27785_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram12_right.bind (run row27785Orientation.signs 2 0xb3844031))).map Grid.toRows)
def box27785_12_gram24_run0 : Option (Grid 12) := box27785_12_gram24_run0Rows.map Grid.ofRows
theorem box27785_12_gram24_run0_eq : (box27785_12_gram12_right.bind (run row27785Orientation.signs 2 0xb3844031)) = box27785_12_gram24_run0 := by decide +kernel

theorem box27785_12_gram24_run : box27785_12_gram12_right.bind (run row27785Orientation.signs 2 0xb3844031) = box27785_12_gram24_run0 :=
  box27785_12_gram24_run0_eq

def box27785_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram24_run0 0 0 4 8 (-88342755530994) false).map Grid.toRows)
def box27785_12_gram24_left : Option (Grid 12) := box27785_12_gram24_leftRows.map Grid.ofRows
theorem box27785_12_gram24_left_eq : splitChild? row27785Orientation.signs box27785_12_gram24_run0 0 0 4 8 (-88342755530994) false = box27785_12_gram24_left := by decide +kernel

def box27785_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram24_run0 0 0 4 8 (-88342755530994) true).map Grid.toRows)
def box27785_12_gram24_right : Option (Grid 12) := box27785_12_gram24_rightRows.map Grid.ofRows
theorem box27785_12_gram24_right_eq : splitChild? row27785Orientation.signs box27785_12_gram24_run0 0 0 4 8 (-88342755530994) true = box27785_12_gram24_right := by decide +kernel

def box27785_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram24_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
def box27785_12_gram40_run0 : Option (Grid 12) := box27785_12_gram40_run0Rows.map Grid.ofRows
theorem box27785_12_gram40_run0_eq : (box27785_12_gram24_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_12_gram40_run0 := by decide +kernel

theorem box27785_12_gram40_run : box27785_12_gram24_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_12_gram40_run0 :=
  box27785_12_gram40_run0_eq

def box27785_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram40_run0 0 0 3 4 (106470064197159) false).map Grid.toRows)
def box27785_12_gram40_left : Option (Grid 12) := box27785_12_gram40_leftRows.map Grid.ofRows
theorem box27785_12_gram40_left_eq : splitChild? row27785Orientation.signs box27785_12_gram40_run0 0 0 3 4 (106470064197159) false = box27785_12_gram40_left := by decide +kernel

def box27785_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram40_run0 0 0 3 4 (106470064197159) true).map Grid.toRows)
def box27785_12_gram40_right : Option (Grid 12) := box27785_12_gram40_rightRows.map Grid.ofRows
theorem box27785_12_gram40_right_eq : splitChild? row27785Orientation.signs box27785_12_gram40_run0 0 0 3 4 (106470064197159) true = box27785_12_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
