module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27785_14_start : Option (Grid 12) := box27785_14_startRows.map Grid.ofRows
theorem box27785_14_start_eq : (some (angleStart row27785Pattern row27785Cuts (208959985835573, 209329421742506))) = box27785_14_start := by decide +kernel

def box27785_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_start.bind (run row27785Orientation.signs 11 0x321076b221303210b27676b284302130637182714390))).map Grid.toRows)
def box27785_14_gram0_run0 : Option (Grid 12) := box27785_14_gram0_run0Rows.map Grid.ofRows
theorem box27785_14_gram0_run0_eq : (box27785_14_start.bind (run row27785Orientation.signs 11 0x321076b221303210b27676b284302130637182714390)) = box27785_14_gram0_run0 := by decide +kernel

theorem box27785_14_gram0_run : box27785_14_start.bind (run row27785Orientation.signs 11 0x321076b221303210b27676b284302130637182714390) = box27785_14_gram0_run0 :=
  box27785_14_gram0_run0_eq

def box27785_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram0_run0 0 0 4 8 (-109404713871097) false).map Grid.toRows)
def box27785_14_gram0_left : Option (Grid 12) := box27785_14_gram0_leftRows.map Grid.ofRows
theorem box27785_14_gram0_left_eq : splitChild? row27785Orientation.signs box27785_14_gram0_run0 0 0 4 8 (-109404713871097) false = box27785_14_gram0_left := by decide +kernel

def box27785_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram0_run0 0 0 4 8 (-109404713871097) true).map Grid.toRows)
def box27785_14_gram0_right : Option (Grid 12) := box27785_14_gram0_rightRows.map Grid.ofRows
theorem box27785_14_gram0_right_eq : splitChild? row27785Orientation.signs box27785_14_gram0_run0 0 0 4 8 (-109404713871097) true = box27785_14_gram0_right := by decide +kernel

theorem box27785_14_gram10_run : box27785_14_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_14_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_14_gram0_right

def box27785_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram0_right 0 0 3 4 (125197668803491) false).map Grid.toRows)
def box27785_14_gram10_left : Option (Grid 12) := box27785_14_gram10_leftRows.map Grid.ofRows
theorem box27785_14_gram10_left_eq : splitChild? row27785Orientation.signs box27785_14_gram0_right 0 0 3 4 (125197668803491) false = box27785_14_gram10_left := by decide +kernel

def box27785_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram0_right 0 0 3 4 (125197668803491) true).map Grid.toRows)
def box27785_14_gram10_right : Option (Grid 12) := box27785_14_gram10_rightRows.map Grid.ofRows
theorem box27785_14_gram10_right_eq : splitChild? row27785Orientation.signs box27785_14_gram0_right 0 0 3 4 (125197668803491) true = box27785_14_gram10_right := by decide +kernel

theorem box27785_14_gram11_run : box27785_14_gram10_left.bind (run row27785Orientation.signs 0 0x0) = box27785_14_gram10_left :=
  run_from_zero row27785Orientation.signs 0 box27785_14_gram10_left

def box27785_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram10_left 0 0 4 8 (-69091538064904) false).map Grid.toRows)
def box27785_14_gram11_left : Option (Grid 12) := box27785_14_gram11_leftRows.map Grid.ofRows
theorem box27785_14_gram11_left_eq : splitChild? row27785Orientation.signs box27785_14_gram10_left 0 0 4 8 (-69091538064904) false = box27785_14_gram11_left := by decide +kernel

def box27785_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram10_left 0 0 4 8 (-69091538064904) true).map Grid.toRows)
def box27785_14_gram11_right : Option (Grid 12) := box27785_14_gram11_rightRows.map Grid.ofRows
theorem box27785_14_gram11_right_eq : splitChild? row27785Orientation.signs box27785_14_gram10_left 0 0 4 8 (-69091538064904) true = box27785_14_gram11_right := by decide +kernel

theorem box27785_14_gram12_run : box27785_14_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_14_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_14_gram11_left

def box27785_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram11_left 0 0 3 4 (88294848402036) false).map Grid.toRows)
def box27785_14_gram12_left : Option (Grid 12) := box27785_14_gram12_leftRows.map Grid.ofRows
theorem box27785_14_gram12_left_eq : splitChild? row27785Orientation.signs box27785_14_gram11_left 0 0 3 4 (88294848402036) false = box27785_14_gram12_left := by decide +kernel

def box27785_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram11_left 0 0 3 4 (88294848402036) true).map Grid.toRows)
def box27785_14_gram12_right : Option (Grid 12) := box27785_14_gram12_rightRows.map Grid.ofRows
theorem box27785_14_gram12_right_eq : splitChild? row27785Orientation.signs box27785_14_gram11_left 0 0 3 4 (88294848402036) true = box27785_14_gram12_right := by decide +kernel

def box27785_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram12_right.bind (run row27785Orientation.signs 1 0x4031))).map Grid.toRows)
def box27785_14_gram26_run0 : Option (Grid 12) := box27785_14_gram26_run0Rows.map Grid.ofRows
theorem box27785_14_gram26_run0_eq : (box27785_14_gram12_right.bind (run row27785Orientation.signs 1 0x4031)) = box27785_14_gram26_run0 := by decide +kernel

theorem box27785_14_gram26_run : box27785_14_gram12_right.bind (run row27785Orientation.signs 1 0x4031) = box27785_14_gram26_run0 :=
  box27785_14_gram26_run0_eq

def box27785_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram26_run0 0 0 4 8 (-89248125968001) false).map Grid.toRows)
def box27785_14_gram26_left : Option (Grid 12) := box27785_14_gram26_leftRows.map Grid.ofRows
theorem box27785_14_gram26_left_eq : splitChild? row27785Orientation.signs box27785_14_gram26_run0 0 0 4 8 (-89248125968001) false = box27785_14_gram26_left := by decide +kernel

def box27785_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram26_run0 0 0 4 8 (-89248125968001) true).map Grid.toRows)
def box27785_14_gram26_right : Option (Grid 12) := box27785_14_gram26_rightRows.map Grid.ofRows
theorem box27785_14_gram26_right_eq : splitChild? row27785Orientation.signs box27785_14_gram26_run0 0 0 4 8 (-89248125968001) true = box27785_14_gram26_right := by decide +kernel

def box27785_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram26_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
def box27785_14_gram44_run0 : Option (Grid 12) := box27785_14_gram44_run0Rows.map Grid.ofRows
theorem box27785_14_gram44_run0_eq : (box27785_14_gram26_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_14_gram44_run0 := by decide +kernel

theorem box27785_14_gram44_run : box27785_14_gram26_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_14_gram44_run0 :=
  box27785_14_gram44_run0_eq

def box27785_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram44_run0 0 0 3 4 (106746258602763) false).map Grid.toRows)
def box27785_14_gram44_left : Option (Grid 12) := box27785_14_gram44_leftRows.map Grid.ofRows
theorem box27785_14_gram44_left_eq : splitChild? row27785Orientation.signs box27785_14_gram44_run0 0 0 3 4 (106746258602763) false = box27785_14_gram44_left := by decide +kernel

def box27785_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram44_run0 0 0 3 4 (106746258602763) true).map Grid.toRows)
def box27785_14_gram44_right : Option (Grid 12) := box27785_14_gram44_rightRows.map Grid.ofRows
theorem box27785_14_gram44_right_eq : splitChild? row27785Orientation.signs box27785_14_gram44_run0 0 0 3 4 (106746258602763) true = box27785_14_gram44_right := by decide +kernel

def box27785_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram44_right.bind (run row27785Orientation.signs 6 0xa19797b4b38454a3b4839143))).map Grid.toRows)
def box27785_14_gram56_run0 : Option (Grid 12) := box27785_14_gram56_run0Rows.map Grid.ofRows
theorem box27785_14_gram56_run0_eq : (box27785_14_gram44_right.bind (run row27785Orientation.signs 6 0xa19797b4b38454a3b4839143)) = box27785_14_gram56_run0 := by decide +kernel

theorem box27785_14_gram56_run : box27785_14_gram44_right.bind (run row27785Orientation.signs 6 0xa19797b4b38454a3b4839143) = box27785_14_gram56_run0 :=
  box27785_14_gram56_run0_eq

def box27785_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram56_run0 0 0 4 8 (-79169832016453) false).map Grid.toRows)
def box27785_14_gram56_left : Option (Grid 12) := box27785_14_gram56_leftRows.map Grid.ofRows
theorem box27785_14_gram56_left_eq : splitChild? row27785Orientation.signs box27785_14_gram56_run0 0 0 4 8 (-79169832016453) false = box27785_14_gram56_left := by decide +kernel

def box27785_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram56_run0 0 0 4 8 (-79169832016453) true).map Grid.toRows)
def box27785_14_gram56_right : Option (Grid 12) := box27785_14_gram56_rightRows.map Grid.ofRows
theorem box27785_14_gram56_right_eq : splitChild? row27785Orientation.signs box27785_14_gram56_run0 0 0 4 8 (-79169832016453) true = box27785_14_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
