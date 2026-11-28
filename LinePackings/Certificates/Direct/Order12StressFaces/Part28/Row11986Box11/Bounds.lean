module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box11986_11_start : Option (Grid 12) := box11986_11_startRows.map Grid.ofRows
theorem box11986_11_start_eq : (some (angleStart row11986Pattern row11986Cuts (207851678114774, 208221114021707))) = box11986_11_start := by decide +kernel

def box11986_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_start.bind (run row11986Orientation.signs 8 0x2130a0533270b5a8a38551737053b072))).map Grid.toRows)
def box11986_11_gram0_run0 : Option (Grid 12) := box11986_11_gram0_run0Rows.map Grid.ofRows
theorem box11986_11_gram0_run0_eq : (box11986_11_start.bind (run row11986Orientation.signs 8 0x2130a0533270b5a8a38551737053b072)) = box11986_11_gram0_run0 := by decide +kernel

theorem box11986_11_gram0_run : box11986_11_start.bind (run row11986Orientation.signs 8 0x2130a0533270b5a8a38551737053b072) = box11986_11_gram0_run0 :=
  box11986_11_gram0_run0_eq

def box11986_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram0_run0 0 0 0 10 (63842938317176) false).map Grid.toRows)
def box11986_11_gram0_left : Option (Grid 12) := box11986_11_gram0_leftRows.map Grid.ofRows
theorem box11986_11_gram0_left_eq : splitChild? row11986Orientation.signs box11986_11_gram0_run0 0 0 0 10 (63842938317176) false = box11986_11_gram0_left := by decide +kernel

def box11986_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram0_run0 0 0 0 10 (63842938317176) true).map Grid.toRows)
def box11986_11_gram0_right : Option (Grid 12) := box11986_11_gram0_rightRows.map Grid.ofRows
theorem box11986_11_gram0_right_eq : splitChild? row11986Orientation.signs box11986_11_gram0_run0 0 0 0 10 (63842938317176) true = box11986_11_gram0_right := by decide +kernel

theorem box11986_11_gram10_run : box11986_11_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_11_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_11_gram0_right

def box11986_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram0_right 0 0 0 5 (103237246826086) false).map Grid.toRows)
def box11986_11_gram10_left : Option (Grid 12) := box11986_11_gram10_leftRows.map Grid.ofRows
theorem box11986_11_gram10_left_eq : splitChild? row11986Orientation.signs box11986_11_gram0_right 0 0 0 5 (103237246826086) false = box11986_11_gram10_left := by decide +kernel

def box11986_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram0_right 0 0 0 5 (103237246826086) true).map Grid.toRows)
def box11986_11_gram10_right : Option (Grid 12) := box11986_11_gram10_rightRows.map Grid.ofRows
theorem box11986_11_gram10_right_eq : splitChild? row11986Orientation.signs box11986_11_gram0_right 0 0 0 5 (103237246826086) true = box11986_11_gram10_right := by decide +kernel

def box11986_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram10_right.bind (run row11986Orientation.signs 2 0x81707053))).map Grid.toRows)
def box11986_11_gram22_run0 : Option (Grid 12) := box11986_11_gram22_run0Rows.map Grid.ofRows
theorem box11986_11_gram22_run0_eq : (box11986_11_gram10_right.bind (run row11986Orientation.signs 2 0x81707053)) = box11986_11_gram22_run0 := by decide +kernel

theorem box11986_11_gram22_run : box11986_11_gram10_right.bind (run row11986Orientation.signs 2 0x81707053) = box11986_11_gram22_run0 :=
  box11986_11_gram22_run0_eq

def box11986_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_run0 0 0 0 10 (136032026169441) false).map Grid.toRows)
def box11986_11_gram22_left : Option (Grid 12) := box11986_11_gram22_leftRows.map Grid.ofRows
theorem box11986_11_gram22_left_eq : splitChild? row11986Orientation.signs box11986_11_gram22_run0 0 0 0 10 (136032026169441) false = box11986_11_gram22_left := by decide +kernel

def box11986_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_run0 0 0 0 10 (136032026169441) true).map Grid.toRows)
def box11986_11_gram22_right : Option (Grid 12) := box11986_11_gram22_rightRows.map Grid.ofRows
theorem box11986_11_gram22_right_eq : splitChild? row11986Orientation.signs box11986_11_gram22_run0 0 0 0 10 (136032026169441) true = box11986_11_gram22_right := by decide +kernel

theorem box11986_11_gram23_run : box11986_11_gram22_left.bind (run row11986Orientation.signs 0 0x0) = box11986_11_gram22_left :=
  run_from_zero row11986Orientation.signs 0 box11986_11_gram22_left

def box11986_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_left 0 0 0 10 (99937482243308) false).map Grid.toRows)
def box11986_11_gram23_left : Option (Grid 12) := box11986_11_gram23_leftRows.map Grid.ofRows
theorem box11986_11_gram23_left_eq : splitChild? row11986Orientation.signs box11986_11_gram22_left 0 0 0 10 (99937482243308) false = box11986_11_gram23_left := by decide +kernel

def box11986_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_left 0 0 0 10 (99937482243308) true).map Grid.toRows)
def box11986_11_gram23_right : Option (Grid 12) := box11986_11_gram23_rightRows.map Grid.ofRows
theorem box11986_11_gram23_right_eq : splitChild? row11986Orientation.signs box11986_11_gram22_left 0 0 0 10 (99937482243308) true = box11986_11_gram23_right := by decide +kernel

theorem box11986_11_gram52_run : box11986_11_gram22_right.bind (run row11986Orientation.signs 0 0x0) = box11986_11_gram22_right :=
  run_from_zero row11986Orientation.signs 0 box11986_11_gram22_right

def box11986_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_right 0 0 0 10 (172126570095574) false).map Grid.toRows)
def box11986_11_gram52_left : Option (Grid 12) := box11986_11_gram52_leftRows.map Grid.ofRows
theorem box11986_11_gram52_left_eq : splitChild? row11986Orientation.signs box11986_11_gram22_right 0 0 0 10 (172126570095574) false = box11986_11_gram52_left := by decide +kernel

def box11986_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram22_right 0 0 0 10 (172126570095574) true).map Grid.toRows)
def box11986_11_gram52_right : Option (Grid 12) := box11986_11_gram52_rightRows.map Grid.ofRows
theorem box11986_11_gram52_right_eq : splitChild? row11986Orientation.signs box11986_11_gram22_right 0 0 0 10 (172126570095574) true = box11986_11_gram52_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
