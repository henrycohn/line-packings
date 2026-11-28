module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27696_12_start : Option (Grid 12) := box27696_12_startRows.map Grid.ofRows
theorem box27696_12_start_eq : (some (angleStart row27696Pattern row27696Cuts (208590549928640, 208959985835573))) = box27696_12_start := by decide +kernel

def box27696_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531))).map Grid.toRows)
def box27696_12_gram0_run0 : Option (Grid 12) := box27696_12_gram0_run0Rows.map Grid.ofRows
theorem box27696_12_gram0_run0_eq : (box27696_12_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531)) = box27696_12_gram0_run0 := by decide +kernel

theorem box27696_12_gram0_run : box27696_12_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531) = box27696_12_gram0_run0 :=
  box27696_12_gram0_run0_eq

def box27696_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram0_run0 0 0 7 11 (-109678195451717) false).map Grid.toRows)
def box27696_12_gram0_left : Option (Grid 12) := box27696_12_gram0_leftRows.map Grid.ofRows
theorem box27696_12_gram0_left_eq : splitChild? row27696Orientation.signs box27696_12_gram0_run0 0 0 7 11 (-109678195451717) false = box27696_12_gram0_left := by decide +kernel

def box27696_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram0_run0 0 0 7 11 (-109678195451717) true).map Grid.toRows)
def box27696_12_gram0_right : Option (Grid 12) := box27696_12_gram0_rightRows.map Grid.ofRows
theorem box27696_12_gram0_right_eq : splitChild? row27696Orientation.signs box27696_12_gram0_run0 0 0 7 11 (-109678195451717) true = box27696_12_gram0_right := by decide +kernel

theorem box27696_12_gram10_run : box27696_12_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_12_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_12_gram0_right

def box27696_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram0_right 0 0 6 7 (96455493595634) false).map Grid.toRows)
def box27696_12_gram10_left : Option (Grid 12) := box27696_12_gram10_leftRows.map Grid.ofRows
theorem box27696_12_gram10_left_eq : splitChild? row27696Orientation.signs box27696_12_gram0_right 0 0 6 7 (96455493595634) false = box27696_12_gram10_left := by decide +kernel

def box27696_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram0_right 0 0 6 7 (96455493595634) true).map Grid.toRows)
def box27696_12_gram10_right : Option (Grid 12) := box27696_12_gram10_rightRows.map Grid.ofRows
theorem box27696_12_gram10_right_eq : splitChild? row27696Orientation.signs box27696_12_gram0_right 0 0 6 7 (96455493595634) true = box27696_12_gram10_right := by decide +kernel

theorem box27696_12_gram11_run : box27696_12_gram10_left.bind (run row27696Orientation.signs 0 0x0) = box27696_12_gram10_left :=
  run_from_zero row27696Orientation.signs 0 box27696_12_gram10_left

def box27696_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram10_left 0 0 7 11 (-68680243777023) false).map Grid.toRows)
def box27696_12_gram11_left : Option (Grid 12) := box27696_12_gram11_leftRows.map Grid.ofRows
theorem box27696_12_gram11_left_eq : splitChild? row27696Orientation.signs box27696_12_gram10_left 0 0 7 11 (-68680243777023) false = box27696_12_gram11_left := by decide +kernel

def box27696_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram10_left 0 0 7 11 (-68680243777023) true).map Grid.toRows)
def box27696_12_gram11_right : Option (Grid 12) := box27696_12_gram11_rightRows.map Grid.ofRows
theorem box27696_12_gram11_right_eq : splitChild? row27696Orientation.signs box27696_12_gram10_left 0 0 7 11 (-68680243777023) true = box27696_12_gram11_right := by decide +kernel

def box27696_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram11_left.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
def box27696_12_gram12_run0 : Option (Grid 12) := box27696_12_gram12_run0Rows.map Grid.ofRows
theorem box27696_12_gram12_run0_eq : (box27696_12_gram11_left.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_12_gram12_run0 := by decide +kernel

theorem box27696_12_gram12_run : box27696_12_gram11_left.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_12_gram12_run0 :=
  box27696_12_gram12_run0_eq

def box27696_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram12_run0 0 0 6 7 (62068892848981) false).map Grid.toRows)
def box27696_12_gram12_left : Option (Grid 12) := box27696_12_gram12_leftRows.map Grid.ofRows
theorem box27696_12_gram12_left_eq : splitChild? row27696Orientation.signs box27696_12_gram12_run0 0 0 6 7 (62068892848981) false = box27696_12_gram12_left := by decide +kernel

def box27696_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram12_run0 0 0 6 7 (62068892848981) true).map Grid.toRows)
def box27696_12_gram12_right : Option (Grid 12) := box27696_12_gram12_rightRows.map Grid.ofRows
theorem box27696_12_gram12_right_eq : splitChild? row27696Orientation.signs box27696_12_gram12_run0 0 0 6 7 (62068892848981) true = box27696_12_gram12_right := by decide +kernel

theorem box27696_12_gram30_run : box27696_12_gram12_right.bind (run row27696Orientation.signs 0 0x0) = box27696_12_gram12_right :=
  run_from_zero row27696Orientation.signs 0 box27696_12_gram12_right

def box27696_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram12_right 0 0 7 11 (-89179219614370) false).map Grid.toRows)
def box27696_12_gram30_left : Option (Grid 12) := box27696_12_gram30_leftRows.map Grid.ofRows
theorem box27696_12_gram30_left_eq : splitChild? row27696Orientation.signs box27696_12_gram12_right 0 0 7 11 (-89179219614370) false = box27696_12_gram30_left := by decide +kernel

def box27696_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram12_right 0 0 7 11 (-89179219614370) true).map Grid.toRows)
def box27696_12_gram30_right : Option (Grid 12) := box27696_12_gram30_rightRows.map Grid.ofRows
theorem box27696_12_gram30_right_eq : splitChild? row27696Orientation.signs box27696_12_gram12_right 0 0 7 11 (-89179219614370) true = box27696_12_gram30_right := by decide +kernel

def box27696_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram30_left.bind (run row27696Orientation.signs 3 0x214042b7b397))).map Grid.toRows)
def box27696_12_gram31_run0 : Option (Grid 12) := box27696_12_gram31_run0Rows.map Grid.ofRows
theorem box27696_12_gram31_run0_eq : (box27696_12_gram30_left.bind (run row27696Orientation.signs 3 0x214042b7b397)) = box27696_12_gram31_run0 := by decide +kernel

theorem box27696_12_gram31_run : box27696_12_gram30_left.bind (run row27696Orientation.signs 3 0x214042b7b397) = box27696_12_gram31_run0 :=
  box27696_12_gram31_run0_eq

def box27696_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram31_run0 0 0 6 7 (79262193222307) false).map Grid.toRows)
def box27696_12_gram31_left : Option (Grid 12) := box27696_12_gram31_leftRows.map Grid.ofRows
theorem box27696_12_gram31_left_eq : splitChild? row27696Orientation.signs box27696_12_gram31_run0 0 0 6 7 (79262193222307) false = box27696_12_gram31_left := by decide +kernel

def box27696_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram31_run0 0 0 6 7 (79262193222307) true).map Grid.toRows)
def box27696_12_gram31_right : Option (Grid 12) := box27696_12_gram31_rightRows.map Grid.ofRows
theorem box27696_12_gram31_right_eq : splitChild? row27696Orientation.signs box27696_12_gram31_run0 0 0 6 7 (79262193222307) true = box27696_12_gram31_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
