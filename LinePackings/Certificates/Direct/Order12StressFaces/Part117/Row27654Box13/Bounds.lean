module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27654_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27654Pattern row27654Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27654_13_start : Option (Grid 12) := box27654_13_startRows.map Grid.ofRows
theorem box27654_13_start_eq : (some (angleStart row27654Pattern row27654Cuts (208590549928640, 208959985835573))) = box27654_13_start := by decide +kernel

def box27654_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_start.bind (run row27654Orientation.signs 6 0x7182a152a052853198609140))).map Grid.toRows)
def box27654_13_gram0_run0 : Option (Grid 12) := box27654_13_gram0_run0Rows.map Grid.ofRows
theorem box27654_13_gram0_run0_eq : (box27654_13_start.bind (run row27654Orientation.signs 6 0x7182a152a052853198609140)) = box27654_13_gram0_run0 := by decide +kernel

theorem box27654_13_gram0_run : box27654_13_start.bind (run row27654Orientation.signs 6 0x7182a152a052853198609140) = box27654_13_gram0_run0 :=
  box27654_13_gram0_run0_eq

def box27654_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram0_run0 0 0 0 7 (119297969891180) false).map Grid.toRows)
def box27654_13_gram0_left : Option (Grid 12) := box27654_13_gram0_leftRows.map Grid.ofRows
theorem box27654_13_gram0_left_eq : splitChild? row27654Orientation.signs box27654_13_gram0_run0 0 0 0 7 (119297969891180) false = box27654_13_gram0_left := by decide +kernel

def box27654_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram0_run0 0 0 0 7 (119297969891180) true).map Grid.toRows)
def box27654_13_gram0_right : Option (Grid 12) := box27654_13_gram0_rightRows.map Grid.ofRows
theorem box27654_13_gram0_right_eq : splitChild? row27654Orientation.signs box27654_13_gram0_run0 0 0 0 7 (119297969891180) true = box27654_13_gram0_right := by decide +kernel

def box27654_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
def box27654_13_gram1_run0 : Option (Grid 12) := box27654_13_gram1_run0Rows.map Grid.ofRows
theorem box27654_13_gram1_run0_eq : (box27654_13_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_13_gram1_run0 := by decide +kernel

theorem box27654_13_gram1_run : box27654_13_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_13_gram1_run0 :=
  box27654_13_gram1_run0_eq

def box27654_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram1_run0 0 0 1 7 (-97036024737693) false).map Grid.toRows)
def box27654_13_gram1_left : Option (Grid 12) := box27654_13_gram1_leftRows.map Grid.ofRows
theorem box27654_13_gram1_left_eq : splitChild? row27654Orientation.signs box27654_13_gram1_run0 0 0 1 7 (-97036024737693) false = box27654_13_gram1_left := by decide +kernel

def box27654_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram1_run0 0 0 1 7 (-97036024737693) true).map Grid.toRows)
def box27654_13_gram1_right : Option (Grid 12) := box27654_13_gram1_rightRows.map Grid.ofRows
theorem box27654_13_gram1_right_eq : splitChild? row27654Orientation.signs box27654_13_gram1_run0 0 0 1 7 (-97036024737693) true = box27654_13_gram1_right := by decide +kernel

def box27654_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram1_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
def box27654_13_gram21_run0 : Option (Grid 12) := box27654_13_gram21_run0Rows.map Grid.ofRows
theorem box27654_13_gram21_run0_eq : (box27654_13_gram1_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_13_gram21_run0 := by decide +kernel

theorem box27654_13_gram21_run : box27654_13_gram1_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_13_gram21_run0 :=
  box27654_13_gram21_run0_eq

def box27654_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram21_run0 0 0 0 7 (78980153378886) false).map Grid.toRows)
def box27654_13_gram21_left : Option (Grid 12) := box27654_13_gram21_leftRows.map Grid.ofRows
theorem box27654_13_gram21_left_eq : splitChild? row27654Orientation.signs box27654_13_gram21_run0 0 0 0 7 (78980153378886) false = box27654_13_gram21_left := by decide +kernel

def box27654_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram21_run0 0 0 0 7 (78980153378886) true).map Grid.toRows)
def box27654_13_gram21_right : Option (Grid 12) := box27654_13_gram21_rightRows.map Grid.ofRows
theorem box27654_13_gram21_right_eq : splitChild? row27654Orientation.signs box27654_13_gram21_run0 0 0 0 7 (78980153378886) true = box27654_13_gram21_right := by decide +kernel

theorem box27654_13_gram23_run : box27654_13_gram21_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram21_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram21_right

def box27654_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram21_right 0 0 1 7 (-62359158420011) false).map Grid.toRows)
def box27654_13_gram23_left : Option (Grid 12) := box27654_13_gram23_leftRows.map Grid.ofRows
theorem box27654_13_gram23_left_eq : splitChild? row27654Orientation.signs box27654_13_gram21_right 0 0 1 7 (-62359158420011) false = box27654_13_gram23_left := by decide +kernel

def box27654_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram21_right 0 0 1 7 (-62359158420011) true).map Grid.toRows)
def box27654_13_gram23_right : Option (Grid 12) := box27654_13_gram23_rightRows.map Grid.ofRows
theorem box27654_13_gram23_right_eq : splitChild? row27654Orientation.signs box27654_13_gram21_right 0 0 1 7 (-62359158420011) true = box27654_13_gram23_right := by decide +kernel

theorem box27654_13_gram24_run : box27654_13_gram23_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram23_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram23_left

def box27654_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram23_left 0 0 0 7 (99139061635033) false).map Grid.toRows)
def box27654_13_gram24_left : Option (Grid 12) := box27654_13_gram24_leftRows.map Grid.ofRows
theorem box27654_13_gram24_left_eq : splitChild? row27654Orientation.signs box27654_13_gram23_left 0 0 0 7 (99139061635033) false = box27654_13_gram24_left := by decide +kernel

def box27654_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram23_left 0 0 0 7 (99139061635033) true).map Grid.toRows)
def box27654_13_gram24_right : Option (Grid 12) := box27654_13_gram24_rightRows.map Grid.ofRows
theorem box27654_13_gram24_right_eq : splitChild? row27654Orientation.signs box27654_13_gram23_left 0 0 0 7 (99139061635033) true = box27654_13_gram24_right := by decide +kernel

theorem box27654_13_gram36_run : box27654_13_gram24_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram24_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram24_right

def box27654_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram24_right 0 0 1 7 (-79697591578852) false).map Grid.toRows)
def box27654_13_gram36_left : Option (Grid 12) := box27654_13_gram36_leftRows.map Grid.ofRows
theorem box27654_13_gram36_left_eq : splitChild? row27654Orientation.signs box27654_13_gram24_right 0 0 1 7 (-79697591578852) false = box27654_13_gram36_left := by decide +kernel

def box27654_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram24_right 0 0 1 7 (-79697591578852) true).map Grid.toRows)
def box27654_13_gram36_right : Option (Grid 12) := box27654_13_gram36_rightRows.map Grid.ofRows
theorem box27654_13_gram36_right_eq : splitChild? row27654Orientation.signs box27654_13_gram24_right 0 0 1 7 (-79697591578852) true = box27654_13_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
