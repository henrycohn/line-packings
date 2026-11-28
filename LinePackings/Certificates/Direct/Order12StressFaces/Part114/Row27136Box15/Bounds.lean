module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27136_15_start : Option (Grid 12) := box27136_15_startRows.map Grid.ofRows
theorem box27136_15_start_eq : (some (angleStart row27136Pattern row27136Cuts (209329421742506, 209698857649439))) = box27136_15_start := by decide +kernel

def box27136_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_start.bind (run row27136Orientation.signs 9 0x2130321092762130719454a3a04376929041))).map Grid.toRows)
def box27136_15_gram0_run0 : Option (Grid 12) := box27136_15_gram0_run0Rows.map Grid.ofRows
theorem box27136_15_gram0_run0_eq : (box27136_15_start.bind (run row27136Orientation.signs 9 0x2130321092762130719454a3a04376929041)) = box27136_15_gram0_run0 := by decide +kernel

theorem box27136_15_gram0_run : box27136_15_start.bind (run row27136Orientation.signs 9 0x2130321092762130719454a3a04376929041) = box27136_15_gram0_run0 :=
  box27136_15_gram0_run0_eq

def box27136_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_run0 0 0 3 7 (121726370613165) false).map Grid.toRows)
def box27136_15_gram0_left : Option (Grid 12) := box27136_15_gram0_leftRows.map Grid.ofRows
theorem box27136_15_gram0_left_eq : splitChild? row27136Orientation.signs box27136_15_gram0_run0 0 0 3 7 (121726370613165) false = box27136_15_gram0_left := by decide +kernel

def box27136_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_run0 0 0 3 7 (121726370613165) true).map Grid.toRows)
def box27136_15_gram0_right : Option (Grid 12) := box27136_15_gram0_rightRows.map Grid.ofRows
theorem box27136_15_gram0_right_eq : splitChild? row27136Orientation.signs box27136_15_gram0_run0 0 0 3 7 (121726370613165) true = box27136_15_gram0_right := by decide +kernel

theorem box27136_15_gram46_run : box27136_15_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram0_right

def box27136_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_right 0 0 4 7 (-82353877748291) false).map Grid.toRows)
def box27136_15_gram46_left : Option (Grid 12) := box27136_15_gram46_leftRows.map Grid.ofRows
theorem box27136_15_gram46_left_eq : splitChild? row27136Orientation.signs box27136_15_gram0_right 0 0 4 7 (-82353877748291) false = box27136_15_gram46_left := by decide +kernel

def box27136_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_right 0 0 4 7 (-82353877748291) true).map Grid.toRows)
def box27136_15_gram46_right : Option (Grid 12) := box27136_15_gram46_rightRows.map Grid.ofRows
theorem box27136_15_gram46_right_eq : splitChild? row27136Orientation.signs box27136_15_gram0_right 0 0 4 7 (-82353877748291) true = box27136_15_gram46_right := by decide +kernel

theorem box27136_15_gram48_run : box27136_15_gram46_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram46_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram46_right

def box27136_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram46_right 0 0 3 7 (165712614131302) false).map Grid.toRows)
def box27136_15_gram48_left : Option (Grid 12) := box27136_15_gram48_leftRows.map Grid.ofRows
theorem box27136_15_gram48_left_eq : splitChild? row27136Orientation.signs box27136_15_gram46_right 0 0 3 7 (165712614131302) false = box27136_15_gram48_left := by decide +kernel

def box27136_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram46_right 0 0 3 7 (165712614131302) true).map Grid.toRows)
def box27136_15_gram48_right : Option (Grid 12) := box27136_15_gram48_rightRows.map Grid.ofRows
theorem box27136_15_gram48_right_eq : splitChild? row27136Orientation.signs box27136_15_gram46_right 0 0 3 7 (165712614131302) true = box27136_15_gram48_right := by decide +kernel

theorem box27136_15_gram49_run : box27136_15_gram48_left.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram48_left :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram48_left

def box27136_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram48_left 0 0 4 7 (-56115124850947) false).map Grid.toRows)
def box27136_15_gram49_left : Option (Grid 12) := box27136_15_gram49_leftRows.map Grid.ofRows
theorem box27136_15_gram49_left_eq : splitChild? row27136Orientation.signs box27136_15_gram48_left 0 0 4 7 (-56115124850947) false = box27136_15_gram49_left := by decide +kernel

def box27136_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram48_left 0 0 4 7 (-56115124850947) true).map Grid.toRows)
def box27136_15_gram49_right : Option (Grid 12) := box27136_15_gram49_rightRows.map Grid.ofRows
theorem box27136_15_gram49_right_eq : splitChild? row27136Orientation.signs box27136_15_gram48_left 0 0 4 7 (-56115124850947) true = box27136_15_gram49_right := by decide +kernel

def box27136_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram49_right.bind (run row27136Orientation.signs 2 0x90439374))).map Grid.toRows)
def box27136_15_gram85_run0 : Option (Grid 12) := box27136_15_gram85_run0Rows.map Grid.ofRows
theorem box27136_15_gram85_run0_eq : (box27136_15_gram49_right.bind (run row27136Orientation.signs 2 0x90439374)) = box27136_15_gram85_run0 := by decide +kernel

theorem box27136_15_gram85_run : box27136_15_gram49_right.bind (run row27136Orientation.signs 2 0x90439374) = box27136_15_gram85_run0 :=
  box27136_15_gram85_run0_eq

def box27136_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram85_run0 0 0 3 7 (143719492372233) false).map Grid.toRows)
def box27136_15_gram85_left : Option (Grid 12) := box27136_15_gram85_leftRows.map Grid.ofRows
theorem box27136_15_gram85_left_eq : splitChild? row27136Orientation.signs box27136_15_gram85_run0 0 0 3 7 (143719492372233) false = box27136_15_gram85_left := by decide +kernel

def box27136_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram85_run0 0 0 3 7 (143719492372233) true).map Grid.toRows)
def box27136_15_gram85_right : Option (Grid 12) := box27136_15_gram85_rightRows.map Grid.ofRows
theorem box27136_15_gram85_right_eq : splitChild? row27136Orientation.signs box27136_15_gram85_run0 0 0 3 7 (143719492372233) true = box27136_15_gram85_right := by decide +kernel

theorem box27136_15_gram86_run : box27136_15_gram85_left.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram85_left :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram85_left

def box27136_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram85_left 0 0 4 7 (-42995748402275) false).map Grid.toRows)
def box27136_15_gram86_left : Option (Grid 12) := box27136_15_gram86_leftRows.map Grid.ofRows
theorem box27136_15_gram86_left_eq : splitChild? row27136Orientation.signs box27136_15_gram85_left 0 0 4 7 (-42995748402275) false = box27136_15_gram86_left := by decide +kernel

def box27136_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram85_left 0 0 4 7 (-42995748402275) true).map Grid.toRows)
def box27136_15_gram86_right : Option (Grid 12) := box27136_15_gram86_rightRows.map Grid.ofRows
theorem box27136_15_gram86_right_eq : splitChild? row27136Orientation.signs box27136_15_gram85_left 0 0 4 7 (-42995748402275) true = box27136_15_gram86_right := by decide +kernel

def box27136_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram85_right.bind (run row27136Orientation.signs 2 0x60727043))).map Grid.toRows)
def box27136_15_gram109_run0 : Option (Grid 12) := box27136_15_gram109_run0Rows.map Grid.ofRows
theorem box27136_15_gram109_run0_eq : (box27136_15_gram85_right.bind (run row27136Orientation.signs 2 0x60727043)) = box27136_15_gram109_run0 := by decide +kernel

theorem box27136_15_gram109_run : box27136_15_gram85_right.bind (run row27136Orientation.signs 2 0x60727043) = box27136_15_gram109_run0 :=
  box27136_15_gram109_run0_eq

def box27136_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram109_run0 0 0 4 7 (-42995748402275) false).map Grid.toRows)
def box27136_15_gram109_left : Option (Grid 12) := box27136_15_gram109_leftRows.map Grid.ofRows
theorem box27136_15_gram109_left_eq : splitChild? row27136Orientation.signs box27136_15_gram109_run0 0 0 4 7 (-42995748402275) false = box27136_15_gram109_left := by decide +kernel

def box27136_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram109_run0 0 0 4 7 (-42995748402275) true).map Grid.toRows)
def box27136_15_gram109_right : Option (Grid 12) := box27136_15_gram109_rightRows.map Grid.ofRows
theorem box27136_15_gram109_right_eq : splitChild? row27136Orientation.signs box27136_15_gram109_run0 0 0 4 7 (-42995748402275) true = box27136_15_gram109_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
