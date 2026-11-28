module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29713_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box29713_13_start : Option (Grid 12) := box29713_13_startRows.map Grid.ofRows
theorem box29713_13_start_eq : (some (angleStart row29713Pattern row29713Cuts (208590549928640, 208959985835573))) = box29713_13_start := by decide +kernel

def box29713_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470))).map Grid.toRows)
def box29713_13_gram0_run0 : Option (Grid 12) := box29713_13_gram0_run0Rows.map Grid.ofRows
theorem box29713_13_gram0_run0_eq : (box29713_13_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470)) = box29713_13_gram0_run0 := by decide +kernel

theorem box29713_13_gram0_run : box29713_13_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470) = box29713_13_gram0_run0 :=
  box29713_13_gram0_run0_eq

def box29713_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram0_run0 0 0 1 10 (115808682528918) false).map Grid.toRows)
def box29713_13_gram0_left : Option (Grid 12) := box29713_13_gram0_leftRows.map Grid.ofRows
theorem box29713_13_gram0_left_eq : splitChild? row29713Orientation.signs box29713_13_gram0_run0 0 0 1 10 (115808682528918) false = box29713_13_gram0_left := by decide +kernel

def box29713_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram0_run0 0 0 1 10 (115808682528918) true).map Grid.toRows)
def box29713_13_gram0_right : Option (Grid 12) := box29713_13_gram0_rightRows.map Grid.ofRows
theorem box29713_13_gram0_right_eq : splitChild? row29713Orientation.signs box29713_13_gram0_run0 0 0 1 10 (115808682528918) true = box29713_13_gram0_right := by decide +kernel

theorem box29713_13_gram1_run : box29713_13_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_13_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_13_gram0_left

def box29713_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram0_left 0 0 5 10 (-95937134669245) false).map Grid.toRows)
def box29713_13_gram1_left : Option (Grid 12) := box29713_13_gram1_leftRows.map Grid.ofRows
theorem box29713_13_gram1_left_eq : splitChild? row29713Orientation.signs box29713_13_gram0_left 0 0 5 10 (-95937134669245) false = box29713_13_gram1_left := by decide +kernel

def box29713_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram0_left 0 0 5 10 (-95937134669245) true).map Grid.toRows)
def box29713_13_gram1_right : Option (Grid 12) := box29713_13_gram1_rightRows.map Grid.ofRows
theorem box29713_13_gram1_right_eq : splitChild? row29713Orientation.signs box29713_13_gram0_left 0 0 5 10 (-95937134669245) true = box29713_13_gram1_right := by decide +kernel

theorem box29713_13_gram13_run : box29713_13_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_13_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_13_gram1_right

def box29713_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram1_right 0 0 1 10 (73746222335493) false).map Grid.toRows)
def box29713_13_gram13_left : Option (Grid 12) := box29713_13_gram13_leftRows.map Grid.ofRows
theorem box29713_13_gram13_left_eq : splitChild? row29713Orientation.signs box29713_13_gram1_right 0 0 1 10 (73746222335493) false = box29713_13_gram13_left := by decide +kernel

def box29713_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram1_right 0 0 1 10 (73746222335493) true).map Grid.toRows)
def box29713_13_gram13_right : Option (Grid 12) := box29713_13_gram13_rightRows.map Grid.ofRows
theorem box29713_13_gram13_right_eq : splitChild? row29713Orientation.signs box29713_13_gram1_right 0 0 1 10 (73746222335493) true = box29713_13_gram13_right := by decide +kernel

theorem box29713_13_gram15_run : box29713_13_gram13_right.bind (run row29713Orientation.signs 0 0x0) = box29713_13_gram13_right :=
  run_from_zero row29713Orientation.signs 0 box29713_13_gram13_right

def box29713_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram13_right 0 0 5 10 (-61809713385787) false).map Grid.toRows)
def box29713_13_gram15_left : Option (Grid 12) := box29713_13_gram15_leftRows.map Grid.ofRows
theorem box29713_13_gram15_left_eq : splitChild? row29713Orientation.signs box29713_13_gram13_right 0 0 5 10 (-61809713385787) false = box29713_13_gram15_left := by decide +kernel

def box29713_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram13_right 0 0 5 10 (-61809713385787) true).map Grid.toRows)
def box29713_13_gram15_right : Option (Grid 12) := box29713_13_gram15_rightRows.map Grid.ofRows
theorem box29713_13_gram15_right_eq : splitChild? row29713Orientation.signs box29713_13_gram13_right 0 0 5 10 (-61809713385787) true = box29713_13_gram15_right := by decide +kernel

def box29713_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram15_left.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
def box29713_13_gram16_run0 : Option (Grid 12) := box29713_13_gram16_run0Rows.map Grid.ofRows
theorem box29713_13_gram16_run0_eq : (box29713_13_gram15_left.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_13_gram16_run0 := by decide +kernel

theorem box29713_13_gram16_run : box29713_13_gram15_left.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_13_gram16_run0 :=
  box29713_13_gram16_run0_eq

def box29713_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram16_run0 0 0 1 10 (94777452432205) false).map Grid.toRows)
def box29713_13_gram16_left : Option (Grid 12) := box29713_13_gram16_leftRows.map Grid.ofRows
theorem box29713_13_gram16_left_eq : splitChild? row29713Orientation.signs box29713_13_gram16_run0 0 0 1 10 (94777452432205) false = box29713_13_gram16_left := by decide +kernel

def box29713_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram16_run0 0 0 1 10 (94777452432205) true).map Grid.toRows)
def box29713_13_gram16_right : Option (Grid 12) := box29713_13_gram16_rightRows.map Grid.ofRows
theorem box29713_13_gram16_right_eq : splitChild? row29713Orientation.signs box29713_13_gram16_run0 0 0 1 10 (94777452432205) true = box29713_13_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
