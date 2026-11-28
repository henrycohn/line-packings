module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box26365_14_start : Option (Grid 12) := box26365_14_startRows.map Grid.ofRows
theorem box26365_14_start_eq : (some (angleStart row26365Pattern row26365Cuts (208959985835573, 209329421742506))) = box26365_14_start := by decide +kernel

def box26365_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_start.bind (run row26365Orientation.signs 13 0x32809640a39454939043b38273826081a2615261806185318460))).map Grid.toRows)
def box26365_14_gram0_run0 : Option (Grid 12) := box26365_14_gram0_run0Rows.map Grid.ofRows
theorem box26365_14_gram0_run0_eq : (box26365_14_start.bind (run row26365Orientation.signs 13 0x32809640a39454939043b38273826081a2615261806185318460)) = box26365_14_gram0_run0 := by decide +kernel

theorem box26365_14_gram0_run : box26365_14_start.bind (run row26365Orientation.signs 13 0x32809640a39454939043b38273826081a2615261806185318460) = box26365_14_gram0_run0 :=
  box26365_14_gram0_run0_eq

def box26365_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_run0 0 0 2 9 (-119053892000608) false).map Grid.toRows)
def box26365_14_gram0_left : Option (Grid 12) := box26365_14_gram0_leftRows.map Grid.ofRows
theorem box26365_14_gram0_left_eq : splitChild? row26365Orientation.signs box26365_14_gram0_run0 0 0 2 9 (-119053892000608) false = box26365_14_gram0_left := by decide +kernel

def box26365_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_run0 0 0 2 9 (-119053892000608) true).map Grid.toRows)
def box26365_14_gram0_right : Option (Grid 12) := box26365_14_gram0_rightRows.map Grid.ofRows
theorem box26365_14_gram0_right_eq : splitChild? row26365Orientation.signs box26365_14_gram0_run0 0 0 2 9 (-119053892000608) true = box26365_14_gram0_right := by decide +kernel

theorem box26365_14_gram1_run : box26365_14_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram0_left

def box26365_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_left 0 0 2 4 (-106642607004708) false).map Grid.toRows)
def box26365_14_gram1_left : Option (Grid 12) := box26365_14_gram1_leftRows.map Grid.ofRows
theorem box26365_14_gram1_left_eq : splitChild? row26365Orientation.signs box26365_14_gram0_left 0 0 2 4 (-106642607004708) false = box26365_14_gram1_left := by decide +kernel

def box26365_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_left 0 0 2 4 (-106642607004708) true).map Grid.toRows)
def box26365_14_gram1_right : Option (Grid 12) := box26365_14_gram1_rightRows.map Grid.ofRows
theorem box26365_14_gram1_right_eq : splitChild? row26365Orientation.signs box26365_14_gram0_left 0 0 2 4 (-106642607004708) true = box26365_14_gram1_right := by decide +kernel

def box26365_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_14_gram2_run0 : Option (Grid 12) := box26365_14_gram2_run0Rows.map Grid.ofRows
theorem box26365_14_gram2_run0_eq : (box26365_14_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_14_gram2_run0 := by decide +kernel

theorem box26365_14_gram2_run : box26365_14_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_14_gram2_run0 :=
  box26365_14_gram2_run0_eq

def box26365_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_run0 0 0 2 9 (-164191656871557) false).map Grid.toRows)
def box26365_14_gram2_left : Option (Grid 12) := box26365_14_gram2_leftRows.map Grid.ofRows
theorem box26365_14_gram2_left_eq : splitChild? row26365Orientation.signs box26365_14_gram2_run0 0 0 2 9 (-164191656871557) false = box26365_14_gram2_left := by decide +kernel

def box26365_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_run0 0 0 2 9 (-164191656871557) true).map Grid.toRows)
def box26365_14_gram2_right : Option (Grid 12) := box26365_14_gram2_rightRows.map Grid.ofRows
theorem box26365_14_gram2_right_eq : splitChild? row26365Orientation.signs box26365_14_gram2_run0 0 0 2 9 (-164191656871557) true = box26365_14_gram2_right := by decide +kernel

theorem box26365_14_gram3_run : box26365_14_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram2_left

def box26365_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_left 0 0 2 4 (-136631600070859) false).map Grid.toRows)
def box26365_14_gram3_left : Option (Grid 12) := box26365_14_gram3_leftRows.map Grid.ofRows
theorem box26365_14_gram3_left_eq : splitChild? row26365Orientation.signs box26365_14_gram2_left 0 0 2 4 (-136631600070859) false = box26365_14_gram3_left := by decide +kernel

def box26365_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_left 0 0 2 4 (-136631600070859) true).map Grid.toRows)
def box26365_14_gram3_right : Option (Grid 12) := box26365_14_gram3_rightRows.map Grid.ofRows
theorem box26365_14_gram3_right_eq : splitChild? row26365Orientation.signs box26365_14_gram2_left 0 0 2 4 (-136631600070859) true = box26365_14_gram3_right := by decide +kernel

theorem box26365_14_gram5_run : box26365_14_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram3_right

def box26365_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram3_right 0 0 2 9 (-186760539307032) false).map Grid.toRows)
def box26365_14_gram5_left : Option (Grid 12) := box26365_14_gram5_leftRows.map Grid.ofRows
theorem box26365_14_gram5_left_eq : splitChild? row26365Orientation.signs box26365_14_gram3_right 0 0 2 9 (-186760539307032) false = box26365_14_gram5_left := by decide +kernel

def box26365_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram3_right 0 0 2 9 (-186760539307032) true).map Grid.toRows)
def box26365_14_gram5_right : Option (Grid 12) := box26365_14_gram5_rightRows.map Grid.ofRows
theorem box26365_14_gram5_right_eq : splitChild? row26365Orientation.signs box26365_14_gram3_right 0 0 2 9 (-186760539307032) true = box26365_14_gram5_right := by decide +kernel

theorem box26365_14_gram25_run : box26365_14_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram5_right

def box26365_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram5_right 0 0 2 4 (-121637103537784) false).map Grid.toRows)
def box26365_14_gram25_left : Option (Grid 12) := box26365_14_gram25_leftRows.map Grid.ofRows
theorem box26365_14_gram25_left_eq : splitChild? row26365Orientation.signs box26365_14_gram5_right 0 0 2 4 (-121637103537784) false = box26365_14_gram25_left := by decide +kernel

def box26365_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram5_right 0 0 2 4 (-121637103537784) true).map Grid.toRows)
def box26365_14_gram25_right : Option (Grid 12) := box26365_14_gram25_rightRows.map Grid.ofRows
theorem box26365_14_gram25_right_eq : splitChild? row26365Orientation.signs box26365_14_gram5_right 0 0 2 4 (-121637103537784) true = box26365_14_gram25_right := by decide +kernel

theorem box26365_14_gram56_run : box26365_14_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram2_right

def box26365_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_right 0 0 2 4 (-136631600070859) false).map Grid.toRows)
def box26365_14_gram56_left : Option (Grid 12) := box26365_14_gram56_leftRows.map Grid.ofRows
theorem box26365_14_gram56_left_eq : splitChild? row26365Orientation.signs box26365_14_gram2_right 0 0 2 4 (-136631600070859) false = box26365_14_gram56_left := by decide +kernel

def box26365_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram2_right 0 0 2 4 (-136631600070859) true).map Grid.toRows)
def box26365_14_gram56_right : Option (Grid 12) := box26365_14_gram56_rightRows.map Grid.ofRows
theorem box26365_14_gram56_right_eq : splitChild? row26365Orientation.signs box26365_14_gram2_right 0 0 2 4 (-136631600070859) true = box26365_14_gram56_right := by decide +kernel

theorem box26365_14_gram58_run : box26365_14_gram56_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram56_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram56_right

def box26365_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram56_right 0 0 2 9 (-141622774436083) false).map Grid.toRows)
def box26365_14_gram58_left : Option (Grid 12) := box26365_14_gram58_leftRows.map Grid.ofRows
theorem box26365_14_gram58_left_eq : splitChild? row26365Orientation.signs box26365_14_gram56_right 0 0 2 9 (-141622774436083) false = box26365_14_gram58_left := by decide +kernel

def box26365_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram56_right 0 0 2 9 (-141622774436083) true).map Grid.toRows)
def box26365_14_gram58_right : Option (Grid 12) := box26365_14_gram58_rightRows.map Grid.ofRows
theorem box26365_14_gram58_right_eq : splitChild? row26365Orientation.signs box26365_14_gram56_right 0 0 2 9 (-141622774436083) true = box26365_14_gram58_right := by decide +kernel

theorem box26365_14_gram59_run : box26365_14_gram58_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram58_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram58_left

def box26365_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram58_left 0 0 2 4 (-121637103537784) false).map Grid.toRows)
def box26365_14_gram59_left : Option (Grid 12) := box26365_14_gram59_leftRows.map Grid.ofRows
theorem box26365_14_gram59_left_eq : splitChild? row26365Orientation.signs box26365_14_gram58_left 0 0 2 4 (-121637103537784) false = box26365_14_gram59_left := by decide +kernel

def box26365_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram58_left 0 0 2 4 (-121637103537784) true).map Grid.toRows)
def box26365_14_gram59_right : Option (Grid 12) := box26365_14_gram59_rightRows.map Grid.ofRows
theorem box26365_14_gram59_right_eq : splitChild? row26365Orientation.signs box26365_14_gram58_left 0 0 2 4 (-121637103537784) true = box26365_14_gram59_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
