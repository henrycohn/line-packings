module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27696_11_start : Option (Grid 12) := box27696_11_startRows.map Grid.ofRows
theorem box27696_11_start_eq : (some (angleStart row27696Pattern row27696Cuts (208221114021707, 208590549928640))) = box27696_11_start := by decide +kernel

def box27696_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531))).map Grid.toRows)
def box27696_11_gram0_run0 : Option (Grid 12) := box27696_11_gram0_run0Rows.map Grid.ofRows
theorem box27696_11_gram0_run0_eq : (box27696_11_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531)) = box27696_11_gram0_run0 := by decide +kernel

theorem box27696_11_gram0_run : box27696_11_start.bind (run row27696Orientation.signs 6 0xa6957395b184618385638531) = box27696_11_gram0_run0 :=
  box27696_11_gram0_run0_eq

def box27696_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram0_run0 0 0 7 11 (-110318059888985) false).map Grid.toRows)
def box27696_11_gram0_left : Option (Grid 12) := box27696_11_gram0_leftRows.map Grid.ofRows
theorem box27696_11_gram0_left_eq : splitChild? row27696Orientation.signs box27696_11_gram0_run0 0 0 7 11 (-110318059888985) false = box27696_11_gram0_left := by decide +kernel

def box27696_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram0_run0 0 0 7 11 (-110318059888985) true).map Grid.toRows)
def box27696_11_gram0_right : Option (Grid 12) := box27696_11_gram0_rightRows.map Grid.ofRows
theorem box27696_11_gram0_right_eq : splitChild? row27696Orientation.signs box27696_11_gram0_run0 0 0 7 11 (-110318059888985) true = box27696_11_gram0_right := by decide +kernel

theorem box27696_11_gram8_run : box27696_11_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_11_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_11_gram0_right

def box27696_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram0_right 0 0 6 7 (97053141706336) false).map Grid.toRows)
def box27696_11_gram8_left : Option (Grid 12) := box27696_11_gram8_leftRows.map Grid.ofRows
theorem box27696_11_gram8_left_eq : splitChild? row27696Orientation.signs box27696_11_gram0_right 0 0 6 7 (97053141706336) false = box27696_11_gram8_left := by decide +kernel

def box27696_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram0_right 0 0 6 7 (97053141706336) true).map Grid.toRows)
def box27696_11_gram8_right : Option (Grid 12) := box27696_11_gram8_rightRows.map Grid.ofRows
theorem box27696_11_gram8_right_eq : splitChild? row27696Orientation.signs box27696_11_gram0_right 0 0 6 7 (97053141706336) true = box27696_11_gram8_right := by decide +kernel

def box27696_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram8_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
def box27696_11_gram9_run0 : Option (Grid 12) := box27696_11_gram9_run0Rows.map Grid.ofRows
theorem box27696_11_gram9_run0_eq : (box27696_11_gram8_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_11_gram9_run0 := by decide +kernel

theorem box27696_11_gram9_run : box27696_11_gram8_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_11_gram9_run0 :=
  box27696_11_gram9_run0_eq

def box27696_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram9_run0 0 0 7 11 (-68453110686722) false).map Grid.toRows)
def box27696_11_gram9_left : Option (Grid 12) := box27696_11_gram9_leftRows.map Grid.ofRows
theorem box27696_11_gram9_left_eq : splitChild? row27696Orientation.signs box27696_11_gram9_run0 0 0 7 11 (-68453110686722) false = box27696_11_gram9_left := by decide +kernel

def box27696_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram9_run0 0 0 7 11 (-68453110686722) true).map Grid.toRows)
def box27696_11_gram9_right : Option (Grid 12) := box27696_11_gram9_rightRows.map Grid.ofRows
theorem box27696_11_gram9_right_eq : splitChild? row27696Orientation.signs box27696_11_gram9_run0 0 0 7 11 (-68453110686722) true = box27696_11_gram9_right := by decide +kernel

def box27696_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram9_left.bind (run row27696Orientation.signs 2 0xa8b7b397))).map Grid.toRows)
def box27696_11_gram10_run0 : Option (Grid 12) := box27696_11_gram10_run0Rows.map Grid.ofRows
theorem box27696_11_gram10_run0_eq : (box27696_11_gram9_left.bind (run row27696Orientation.signs 2 0xa8b7b397)) = box27696_11_gram10_run0 := by decide +kernel

theorem box27696_11_gram10_run : box27696_11_gram9_left.bind (run row27696Orientation.signs 2 0xa8b7b397) = box27696_11_gram10_run0 :=
  box27696_11_gram10_run0_eq

def box27696_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram10_run0 0 0 6 7 (61820651595397) false).map Grid.toRows)
def box27696_11_gram10_left : Option (Grid 12) := box27696_11_gram10_leftRows.map Grid.ofRows
theorem box27696_11_gram10_left_eq : splitChild? row27696Orientation.signs box27696_11_gram10_run0 0 0 6 7 (61820651595397) false = box27696_11_gram10_left := by decide +kernel

def box27696_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram10_run0 0 0 6 7 (61820651595397) true).map Grid.toRows)
def box27696_11_gram10_right : Option (Grid 12) := box27696_11_gram10_rightRows.map Grid.ofRows
theorem box27696_11_gram10_right_eq : splitChild? row27696Orientation.signs box27696_11_gram10_run0 0 0 6 7 (61820651595397) true = box27696_11_gram10_right := by decide +kernel

theorem box27696_11_gram22_run : box27696_11_gram10_right.bind (run row27696Orientation.signs 0 0x0) = box27696_11_gram10_right :=
  run_from_zero row27696Orientation.signs 0 box27696_11_gram10_right

def box27696_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram10_right 0 0 7 11 (-89385585287854) false).map Grid.toRows)
def box27696_11_gram22_left : Option (Grid 12) := box27696_11_gram22_leftRows.map Grid.ofRows
theorem box27696_11_gram22_left_eq : splitChild? row27696Orientation.signs box27696_11_gram10_right 0 0 7 11 (-89385585287854) false = box27696_11_gram22_left := by decide +kernel

def box27696_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram10_right 0 0 7 11 (-89385585287854) true).map Grid.toRows)
def box27696_11_gram22_right : Option (Grid 12) := box27696_11_gram22_rightRows.map Grid.ofRows
theorem box27696_11_gram22_right_eq : splitChild? row27696Orientation.signs box27696_11_gram10_right 0 0 7 11 (-89385585287854) true = box27696_11_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
