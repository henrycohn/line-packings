module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27654_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27654Pattern row27654Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27654_11_start : Option (Grid 12) := box27654_11_startRows.map Grid.ofRows
theorem box27654_11_start_eq : (some (angleStart row27654Pattern row27654Cuts (207851678114774, 208221114021707))) = box27654_11_start := by decide +kernel

def box27654_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_start.bind (run row27654Orientation.signs 8 0xb5a271827082a152a052853198609140))).map Grid.toRows)
def box27654_11_gram0_run0 : Option (Grid 12) := box27654_11_gram0_run0Rows.map Grid.ofRows
theorem box27654_11_gram0_run0_eq : (box27654_11_start.bind (run row27654Orientation.signs 8 0xb5a271827082a152a052853198609140)) = box27654_11_gram0_run0 := by decide +kernel

theorem box27654_11_gram0_run : box27654_11_start.bind (run row27654Orientation.signs 8 0xb5a271827082a152a052853198609140) = box27654_11_gram0_run0 :=
  box27654_11_gram0_run0_eq

def box27654_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram0_run0 0 0 0 7 (117807926086785) false).map Grid.toRows)
def box27654_11_gram0_left : Option (Grid 12) := box27654_11_gram0_leftRows.map Grid.ofRows
theorem box27654_11_gram0_left_eq : splitChild? row27654Orientation.signs box27654_11_gram0_run0 0 0 0 7 (117807926086785) false = box27654_11_gram0_left := by decide +kernel

def box27654_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram0_run0 0 0 0 7 (117807926086785) true).map Grid.toRows)
def box27654_11_gram0_right : Option (Grid 12) := box27654_11_gram0_rightRows.map Grid.ofRows
theorem box27654_11_gram0_right_eq : splitChild? row27654Orientation.signs box27654_11_gram0_run0 0 0 0 7 (117807926086785) true = box27654_11_gram0_right := by decide +kernel

def box27654_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
def box27654_11_gram1_run0 : Option (Grid 12) := box27654_11_gram1_run0Rows.map Grid.ofRows
theorem box27654_11_gram1_run0_eq : (box27654_11_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_11_gram1_run0 := by decide +kernel

theorem box27654_11_gram1_run : box27654_11_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_11_gram1_run0 :=
  box27654_11_gram1_run0_eq

def box27654_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_run0 0 0 1 7 (-98134611637603) false).map Grid.toRows)
def box27654_11_gram1_left : Option (Grid 12) := box27654_11_gram1_leftRows.map Grid.ofRows
theorem box27654_11_gram1_left_eq : splitChild? row27654Orientation.signs box27654_11_gram1_run0 0 0 1 7 (-98134611637603) false = box27654_11_gram1_left := by decide +kernel

def box27654_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_run0 0 0 1 7 (-98134611637603) true).map Grid.toRows)
def box27654_11_gram1_right : Option (Grid 12) := box27654_11_gram1_rightRows.map Grid.ofRows
theorem box27654_11_gram1_right_eq : splitChild? row27654Orientation.signs box27654_11_gram1_run0 0 0 1 7 (-98134611637603) true = box27654_11_gram1_right := by decide +kernel

theorem box27654_11_gram23_run : box27654_11_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram1_right

def box27654_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_right 0 0 0 7 (75835771240165) false).map Grid.toRows)
def box27654_11_gram23_left : Option (Grid 12) := box27654_11_gram23_leftRows.map Grid.ofRows
theorem box27654_11_gram23_left_eq : splitChild? row27654Orientation.signs box27654_11_gram1_right 0 0 0 7 (75835771240165) false = box27654_11_gram23_left := by decide +kernel

def box27654_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_right 0 0 0 7 (75835771240165) true).map Grid.toRows)
def box27654_11_gram23_right : Option (Grid 12) := box27654_11_gram23_rightRows.map Grid.ofRows
theorem box27654_11_gram23_right_eq : splitChild? row27654Orientation.signs box27654_11_gram1_right 0 0 0 7 (75835771240165) true = box27654_11_gram23_right := by decide +kernel

theorem box27654_11_gram25_run : box27654_11_gram23_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram23_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram23_right

def box27654_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram23_right 0 0 1 7 (-61815291021351) false).map Grid.toRows)
def box27654_11_gram25_left : Option (Grid 12) := box27654_11_gram25_leftRows.map Grid.ofRows
theorem box27654_11_gram25_left_eq : splitChild? row27654Orientation.signs box27654_11_gram23_right 0 0 1 7 (-61815291021351) false = box27654_11_gram25_left := by decide +kernel

def box27654_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram23_right 0 0 1 7 (-61815291021351) true).map Grid.toRows)
def box27654_11_gram25_right : Option (Grid 12) := box27654_11_gram25_rightRows.map Grid.ofRows
theorem box27654_11_gram25_right_eq : splitChild? row27654Orientation.signs box27654_11_gram23_right 0 0 1 7 (-61815291021351) true = box27654_11_gram25_right := by decide +kernel

theorem box27654_11_gram26_run : box27654_11_gram25_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram25_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram25_left

def box27654_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram25_left 0 0 0 7 (96821848663475) false).map Grid.toRows)
def box27654_11_gram26_left : Option (Grid 12) := box27654_11_gram26_leftRows.map Grid.ofRows
theorem box27654_11_gram26_left_eq : splitChild? row27654Orientation.signs box27654_11_gram25_left 0 0 0 7 (96821848663475) false = box27654_11_gram26_left := by decide +kernel

def box27654_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram25_left 0 0 0 7 (96821848663475) true).map Grid.toRows)
def box27654_11_gram26_right : Option (Grid 12) := box27654_11_gram26_rightRows.map Grid.ofRows
theorem box27654_11_gram26_right_eq : splitChild? row27654Orientation.signs box27654_11_gram25_left 0 0 0 7 (96821848663475) true = box27654_11_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
