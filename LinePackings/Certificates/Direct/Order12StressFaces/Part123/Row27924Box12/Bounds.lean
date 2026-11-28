module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27924_12_start : Option (Grid 12) := box27924_12_startRows.map Grid.ofRows
theorem box27924_12_start_eq : (some (angleStart row27924Pattern row27924Cuts (208221114021707, 208590549928640))) = box27924_12_start := by decide +kernel

def box27924_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_start.bind (run row27924Orientation.signs 5 0x32107398a184b0932150))).map Grid.toRows)
def box27924_12_gram0_run0 : Option (Grid 12) := box27924_12_gram0_run0Rows.map Grid.ofRows
theorem box27924_12_gram0_run0_eq : (box27924_12_start.bind (run row27924Orientation.signs 5 0x32107398a184b0932150)) = box27924_12_gram0_run0 := by decide +kernel

theorem box27924_12_gram0_run : box27924_12_start.bind (run row27924Orientation.signs 5 0x32107398a184b0932150) = box27924_12_gram0_run0 :=
  box27924_12_gram0_run0_eq

def box27924_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram0_run0 0 0 1 7 (-112946228300140) false).map Grid.toRows)
def box27924_12_gram0_left : Option (Grid 12) := box27924_12_gram0_leftRows.map Grid.ofRows
theorem box27924_12_gram0_left_eq : splitChild? row27924Orientation.signs box27924_12_gram0_run0 0 0 1 7 (-112946228300140) false = box27924_12_gram0_left := by decide +kernel

def box27924_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram0_run0 0 0 1 7 (-112946228300140) true).map Grid.toRows)
def box27924_12_gram0_right : Option (Grid 12) := box27924_12_gram0_rightRows.map Grid.ofRows
theorem box27924_12_gram0_right_eq : splitChild? row27924Orientation.signs box27924_12_gram0_run0 0 0 1 7 (-112946228300140) true = box27924_12_gram0_right := by decide +kernel

theorem box27924_12_gram14_run : box27924_12_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_12_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_12_gram0_right

def box27924_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram0_right 0 0 3 7 (101256617622810) false).map Grid.toRows)
def box27924_12_gram14_left : Option (Grid 12) := box27924_12_gram14_leftRows.map Grid.ofRows
theorem box27924_12_gram14_left_eq : splitChild? row27924Orientation.signs box27924_12_gram0_right 0 0 3 7 (101256617622810) false = box27924_12_gram14_left := by decide +kernel

def box27924_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram0_right 0 0 3 7 (101256617622810) true).map Grid.toRows)
def box27924_12_gram14_right : Option (Grid 12) := box27924_12_gram14_rightRows.map Grid.ofRows
theorem box27924_12_gram14_right_eq : splitChild? row27924Orientation.signs box27924_12_gram0_right 0 0 3 7 (101256617622810) true = box27924_12_gram14_right := by decide +kernel

theorem box27924_12_gram15_run : box27924_12_gram14_left.bind (run row27924Orientation.signs 0 0x0) = box27924_12_gram14_left :=
  run_from_zero row27924Orientation.signs 0 box27924_12_gram14_left

def box27924_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram14_left 0 0 1 7 (-69767194892299) false).map Grid.toRows)
def box27924_12_gram15_left : Option (Grid 12) := box27924_12_gram15_leftRows.map Grid.ofRows
theorem box27924_12_gram15_left_eq : splitChild? row27924Orientation.signs box27924_12_gram14_left 0 0 1 7 (-69767194892299) false = box27924_12_gram15_left := by decide +kernel

def box27924_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram14_left 0 0 1 7 (-69767194892299) true).map Grid.toRows)
def box27924_12_gram15_right : Option (Grid 12) := box27924_12_gram15_rightRows.map Grid.ofRows
theorem box27924_12_gram15_right_eq : splitChild? row27924Orientation.signs box27924_12_gram14_left 0 0 1 7 (-69767194892299) true = box27924_12_gram15_right := by decide +kernel

def box27924_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram15_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
def box27924_12_gram16_run0 : Option (Grid 12) := box27924_12_gram16_run0Rows.map Grid.ofRows
theorem box27924_12_gram16_run0_eq : (box27924_12_gram15_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_12_gram16_run0 := by decide +kernel

theorem box27924_12_gram16_run : box27924_12_gram15_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_12_gram16_run0 :=
  box27924_12_gram16_run0_eq

def box27924_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram16_run0 0 0 3 7 (63922389553634) false).map Grid.toRows)
def box27924_12_gram16_left : Option (Grid 12) := box27924_12_gram16_leftRows.map Grid.ofRows
theorem box27924_12_gram16_left_eq : splitChild? row27924Orientation.signs box27924_12_gram16_run0 0 0 3 7 (63922389553634) false = box27924_12_gram16_left := by decide +kernel

def box27924_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram16_run0 0 0 3 7 (63922389553634) true).map Grid.toRows)
def box27924_12_gram16_right : Option (Grid 12) := box27924_12_gram16_rightRows.map Grid.ofRows
theorem box27924_12_gram16_right_eq : splitChild? row27924Orientation.signs box27924_12_gram16_run0 0 0 3 7 (63922389553634) true = box27924_12_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
