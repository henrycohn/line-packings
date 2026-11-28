module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27919_11_start : Option (Grid 12) := box27919_11_startRows.map Grid.ofRows
theorem box27919_11_start_eq : (some (angleStart row27919Pattern row27919Cuts (207851678114774, 208221114021707))) = box27919_11_start := by decide +kernel

def box27919_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_start.bind (run row27919Orientation.signs 3 0xb48192b5b152))).map Grid.toRows)
def box27919_11_gram0_run0 : Option (Grid 12) := box27919_11_gram0_run0Rows.map Grid.ofRows
theorem box27919_11_gram0_run0_eq : (box27919_11_start.bind (run row27919Orientation.signs 3 0xb48192b5b152)) = box27919_11_gram0_run0 := by decide +kernel

theorem box27919_11_gram0_run : box27919_11_start.bind (run row27919Orientation.signs 3 0xb48192b5b152) = box27919_11_gram0_run0 :=
  box27919_11_gram0_run0_eq

def box27919_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram0_run0 0 0 3 7 (116709885230614) false).map Grid.toRows)
def box27919_11_gram0_left : Option (Grid 12) := box27919_11_gram0_leftRows.map Grid.ofRows
theorem box27919_11_gram0_left_eq : splitChild? row27919Orientation.signs box27919_11_gram0_run0 0 0 3 7 (116709885230614) false = box27919_11_gram0_left := by decide +kernel

def box27919_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram0_run0 0 0 3 7 (116709885230614) true).map Grid.toRows)
def box27919_11_gram0_right : Option (Grid 12) := box27919_11_gram0_rightRows.map Grid.ofRows
theorem box27919_11_gram0_right_eq : splitChild? row27919Orientation.signs box27919_11_gram0_run0 0 0 3 7 (116709885230614) true = box27919_11_gram0_right := by decide +kernel

theorem box27919_11_gram1_run : box27919_11_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram0_left

def box27919_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram0_left 0 0 1 7 (-115052523533645) false).map Grid.toRows)
def box27919_11_gram1_left : Option (Grid 12) := box27919_11_gram1_leftRows.map Grid.ofRows
theorem box27919_11_gram1_left_eq : splitChild? row27919Orientation.signs box27919_11_gram0_left 0 0 1 7 (-115052523533645) false = box27919_11_gram1_left := by decide +kernel

def box27919_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram0_left 0 0 1 7 (-115052523533645) true).map Grid.toRows)
def box27919_11_gram1_right : Option (Grid 12) := box27919_11_gram1_rightRows.map Grid.ofRows
theorem box27919_11_gram1_right_eq : splitChild? row27919Orientation.signs box27919_11_gram0_left 0 0 1 7 (-115052523533645) true = box27919_11_gram1_right := by decide +kernel

theorem box27919_11_gram19_run : box27919_11_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram1_right

def box27919_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram1_right 0 0 3 7 (71102927817856) false).map Grid.toRows)
def box27919_11_gram19_left : Option (Grid 12) := box27919_11_gram19_leftRows.map Grid.ofRows
theorem box27919_11_gram19_left_eq : splitChild? row27919Orientation.signs box27919_11_gram1_right 0 0 3 7 (71102927817856) false = box27919_11_gram19_left := by decide +kernel

def box27919_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram1_right 0 0 3 7 (71102927817856) true).map Grid.toRows)
def box27919_11_gram19_right : Option (Grid 12) := box27919_11_gram19_rightRows.map Grid.ofRows
theorem box27919_11_gram19_right_eq : splitChild? row27919Orientation.signs box27919_11_gram1_right 0 0 3 7 (71102927817856) true = box27919_11_gram19_right := by decide +kernel

theorem box27919_11_gram20_run : box27919_11_gram19_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram19_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram19_left

def box27919_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram19_left 0 0 1 7 (-70274246969372) false).map Grid.toRows)
def box27919_11_gram20_left : Option (Grid 12) := box27919_11_gram20_leftRows.map Grid.ofRows
theorem box27919_11_gram20_left_eq : splitChild? row27919Orientation.signs box27919_11_gram19_left 0 0 1 7 (-70274246969372) false = box27919_11_gram20_left := by decide +kernel

def box27919_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram19_left 0 0 1 7 (-70274246969372) true).map Grid.toRows)
def box27919_11_gram20_right : Option (Grid 12) := box27919_11_gram20_rightRows.map Grid.ofRows
theorem box27919_11_gram20_right_eq : splitChild? row27919Orientation.signs box27919_11_gram19_left 0 0 1 7 (-70274246969372) true = box27919_11_gram20_right := by decide +kernel

def box27919_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram20_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
def box27919_11_gram21_run0 : Option (Grid 12) := box27919_11_gram21_run0Rows.map Grid.ofRows
theorem box27919_11_gram21_run0_eq : (box27919_11_gram20_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_11_gram21_run0 := by decide +kernel

theorem box27919_11_gram21_run : box27919_11_gram20_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_11_gram21_run0 :=
  box27919_11_gram21_run0_eq

def box27919_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram21_run0 0 0 3 7 (48299449111477) false).map Grid.toRows)
def box27919_11_gram21_left : Option (Grid 12) := box27919_11_gram21_leftRows.map Grid.ofRows
theorem box27919_11_gram21_left_eq : splitChild? row27919Orientation.signs box27919_11_gram21_run0 0 0 3 7 (48299449111477) false = box27919_11_gram21_left := by decide +kernel

def box27919_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram21_run0 0 0 3 7 (48299449111477) true).map Grid.toRows)
def box27919_11_gram21_right : Option (Grid 12) := box27919_11_gram21_rightRows.map Grid.ofRows
theorem box27919_11_gram21_right_eq : splitChild? row27919Orientation.signs box27919_11_gram21_run0 0 0 3 7 (48299449111477) true = box27919_11_gram21_right := by decide +kernel

def box27919_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram21_left.bind (run row27919Orientation.signs 2 0x43759783))).map Grid.toRows)
def box27919_11_gram22_run0 : Option (Grid 12) := box27919_11_gram22_run0Rows.map Grid.ofRows
theorem box27919_11_gram22_run0_eq : (box27919_11_gram21_left.bind (run row27919Orientation.signs 2 0x43759783)) = box27919_11_gram22_run0 := by decide +kernel

theorem box27919_11_gram22_run : box27919_11_gram21_left.bind (run row27919Orientation.signs 2 0x43759783) = box27919_11_gram22_run0 :=
  box27919_11_gram22_run0_eq

def box27919_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram22_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
def box27919_11_gram22_left : Option (Grid 12) := box27919_11_gram22_leftRows.map Grid.ofRows
theorem box27919_11_gram22_left_eq : splitChild? row27919Orientation.signs box27919_11_gram22_run0 0 0 1 7 (-92663385251509) false = box27919_11_gram22_left := by decide +kernel

def box27919_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram22_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
def box27919_11_gram22_right : Option (Grid 12) := box27919_11_gram22_rightRows.map Grid.ofRows
theorem box27919_11_gram22_right_eq : splitChild? row27919Orientation.signs box27919_11_gram22_run0 0 0 1 7 (-92663385251509) true = box27919_11_gram22_right := by decide +kernel

def box27919_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram21_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_11_gram53_run0 : Option (Grid 12) := box27919_11_gram53_run0Rows.map Grid.ofRows
theorem box27919_11_gram53_run0_eq : (box27919_11_gram21_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_11_gram53_run0 := by decide +kernel

theorem box27919_11_gram53_run : box27919_11_gram21_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_11_gram53_run0 :=
  box27919_11_gram53_run0_eq

def box27919_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram53_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
def box27919_11_gram53_left : Option (Grid 12) := box27919_11_gram53_leftRows.map Grid.ofRows
theorem box27919_11_gram53_left_eq : splitChild? row27919Orientation.signs box27919_11_gram53_run0 0 0 1 7 (-92663385251509) false = box27919_11_gram53_left := by decide +kernel

def box27919_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram53_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
def box27919_11_gram53_right : Option (Grid 12) := box27919_11_gram53_rightRows.map Grid.ofRows
theorem box27919_11_gram53_right_eq : splitChild? row27919Orientation.signs box27919_11_gram53_run0 0 0 1 7 (-92663385251509) true = box27919_11_gram53_right := by decide +kernel

theorem box27919_11_gram109_run : box27919_11_gram19_right.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram19_right :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram19_right

def box27919_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram19_right 0 0 1 7 (-70274246969372) false).map Grid.toRows)
def box27919_11_gram109_left : Option (Grid 12) := box27919_11_gram109_leftRows.map Grid.ofRows
theorem box27919_11_gram109_left_eq : splitChild? row27919Orientation.signs box27919_11_gram19_right 0 0 1 7 (-70274246969372) false = box27919_11_gram109_left := by decide +kernel

def box27919_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram19_right 0 0 1 7 (-70274246969372) true).map Grid.toRows)
def box27919_11_gram109_right : Option (Grid 12) := box27919_11_gram109_rightRows.map Grid.ofRows
theorem box27919_11_gram109_right_eq : splitChild? row27919Orientation.signs box27919_11_gram19_right 0 0 1 7 (-70274246969372) true = box27919_11_gram109_right := by decide +kernel

def box27919_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram109_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_11_gram110_run0 : Option (Grid 12) := box27919_11_gram110_run0Rows.map Grid.ofRows
theorem box27919_11_gram110_run0_eq : (box27919_11_gram109_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_11_gram110_run0 := by decide +kernel

theorem box27919_11_gram110_run : box27919_11_gram109_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_11_gram110_run0 :=
  box27919_11_gram110_run0_eq

def box27919_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram110_run0 0 0 3 7 (93906406524235) false).map Grid.toRows)
def box27919_11_gram110_left : Option (Grid 12) := box27919_11_gram110_leftRows.map Grid.ofRows
theorem box27919_11_gram110_left_eq : splitChild? row27919Orientation.signs box27919_11_gram110_run0 0 0 3 7 (93906406524235) false = box27919_11_gram110_left := by decide +kernel

def box27919_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram110_run0 0 0 3 7 (93906406524235) true).map Grid.toRows)
def box27919_11_gram110_right : Option (Grid 12) := box27919_11_gram110_rightRows.map Grid.ofRows
theorem box27919_11_gram110_right_eq : splitChild? row27919Orientation.signs box27919_11_gram110_run0 0 0 3 7 (93906406524235) true = box27919_11_gram110_right := by decide +kernel

theorem box27919_11_gram111_run : box27919_11_gram110_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram110_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram110_left

def box27919_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram110_left 0 0 1 7 (-92663385251509) false).map Grid.toRows)
def box27919_11_gram111_left : Option (Grid 12) := box27919_11_gram111_leftRows.map Grid.ofRows
theorem box27919_11_gram111_left_eq : splitChild? row27919Orientation.signs box27919_11_gram110_left 0 0 1 7 (-92663385251509) false = box27919_11_gram111_left := by decide +kernel

def box27919_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram110_left 0 0 1 7 (-92663385251509) true).map Grid.toRows)
def box27919_11_gram111_right : Option (Grid 12) := box27919_11_gram111_rightRows.map Grid.ofRows
theorem box27919_11_gram111_right_eq : splitChild? row27919Orientation.signs box27919_11_gram110_left 0 0 1 7 (-92663385251509) true = box27919_11_gram111_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
