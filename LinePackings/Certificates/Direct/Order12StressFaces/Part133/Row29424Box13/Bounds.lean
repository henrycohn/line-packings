module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box29424_13_start : Option (Grid 12) := box29424_13_startRows.map Grid.ofRows
theorem box29424_13_start_eq : (some (angleStart row29424Pattern row29424Cuts (208590549928640, 208959985835573))) = box29424_13_start := by decide +kernel

def box29424_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_13_gram0_run0 : Option (Grid 12) := box29424_13_gram0_run0Rows.map Grid.ofRows
theorem box29424_13_gram0_run0_eq : (box29424_13_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_13_gram0_run0 := by decide +kernel

theorem box29424_13_gram0_run : box29424_13_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_13_gram0_run0 :=
  box29424_13_gram0_run0_eq

def box29424_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram0_run0 0 0 0 8 (130292139354320) false).map Grid.toRows)
def box29424_13_gram0_left : Option (Grid 12) := box29424_13_gram0_leftRows.map Grid.ofRows
theorem box29424_13_gram0_left_eq : splitChild? row29424Orientation.signs box29424_13_gram0_run0 0 0 0 8 (130292139354320) false = box29424_13_gram0_left := by decide +kernel

def box29424_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram0_run0 0 0 0 8 (130292139354320) true).map Grid.toRows)
def box29424_13_gram0_right : Option (Grid 12) := box29424_13_gram0_rightRows.map Grid.ofRows
theorem box29424_13_gram0_right_eq : splitChild? row29424Orientation.signs box29424_13_gram0_run0 0 0 0 8 (130292139354320) true = box29424_13_gram0_right := by decide +kernel

theorem box29424_13_gram20_run : box29424_13_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_13_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_13_gram0_right

def box29424_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram0_right 0 0 2 4 (-102867562511673) false).map Grid.toRows)
def box29424_13_gram20_left : Option (Grid 12) := box29424_13_gram20_leftRows.map Grid.ofRows
theorem box29424_13_gram20_left_eq : splitChild? row29424Orientation.signs box29424_13_gram0_right 0 0 2 4 (-102867562511673) false = box29424_13_gram20_left := by decide +kernel

def box29424_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram0_right 0 0 2 4 (-102867562511673) true).map Grid.toRows)
def box29424_13_gram20_right : Option (Grid 12) := box29424_13_gram20_rightRows.map Grid.ofRows
theorem box29424_13_gram20_right_eq : splitChild? row29424Orientation.signs box29424_13_gram0_right 0 0 2 4 (-102867562511673) true = box29424_13_gram20_right := by decide +kernel

theorem box29424_13_gram21_run : box29424_13_gram20_left.bind (run row29424Orientation.signs 0 0x0) = box29424_13_gram20_left :=
  run_from_zero row29424Orientation.signs 0 box29424_13_gram20_left

def box29424_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram20_left 0 0 0 8 (169626062594946) false).map Grid.toRows)
def box29424_13_gram21_left : Option (Grid 12) := box29424_13_gram21_leftRows.map Grid.ofRows
theorem box29424_13_gram21_left_eq : splitChild? row29424Orientation.signs box29424_13_gram20_left 0 0 0 8 (169626062594946) false = box29424_13_gram21_left := by decide +kernel

def box29424_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram20_left 0 0 0 8 (169626062594946) true).map Grid.toRows)
def box29424_13_gram21_right : Option (Grid 12) := box29424_13_gram21_rightRows.map Grid.ofRows
theorem box29424_13_gram21_right_eq : splitChild? row29424Orientation.signs box29424_13_gram20_left 0 0 0 8 (169626062594946) true = box29424_13_gram21_right := by decide +kernel

theorem box29424_13_gram43_run : box29424_13_gram21_right.bind (run row29424Orientation.signs 0 0x0) = box29424_13_gram21_right :=
  run_from_zero row29424Orientation.signs 0 box29424_13_gram21_right

def box29424_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram21_right 0 0 2 4 (-135416667640549) false).map Grid.toRows)
def box29424_13_gram43_left : Option (Grid 12) := box29424_13_gram43_leftRows.map Grid.ofRows
theorem box29424_13_gram43_left_eq : splitChild? row29424Orientation.signs box29424_13_gram21_right 0 0 2 4 (-135416667640549) false = box29424_13_gram43_left := by decide +kernel

def box29424_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram21_right 0 0 2 4 (-135416667640549) true).map Grid.toRows)
def box29424_13_gram43_right : Option (Grid 12) := box29424_13_gram43_rightRows.map Grid.ofRows
theorem box29424_13_gram43_right_eq : splitChild? row29424Orientation.signs box29424_13_gram21_right 0 0 2 4 (-135416667640549) true = box29424_13_gram43_right := by decide +kernel

def box29424_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram43_right.bind (run row29424Orientation.signs 2 0x76426042))).map Grid.toRows)
def box29424_13_gram45_run0 : Option (Grid 12) := box29424_13_gram45_run0Rows.map Grid.ofRows
theorem box29424_13_gram45_run0_eq : (box29424_13_gram43_right.bind (run row29424Orientation.signs 2 0x76426042)) = box29424_13_gram45_run0 := by decide +kernel

theorem box29424_13_gram45_run : box29424_13_gram43_right.bind (run row29424Orientation.signs 2 0x76426042) = box29424_13_gram45_run0 :=
  box29424_13_gram45_run0_eq

def box29424_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram45_run0 0 0 0 8 (189293024215259) false).map Grid.toRows)
def box29424_13_gram45_left : Option (Grid 12) := box29424_13_gram45_leftRows.map Grid.ofRows
theorem box29424_13_gram45_left_eq : splitChild? row29424Orientation.signs box29424_13_gram45_run0 0 0 0 8 (189293024215259) false = box29424_13_gram45_left := by decide +kernel

def box29424_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram45_run0 0 0 0 8 (189293024215259) true).map Grid.toRows)
def box29424_13_gram45_right : Option (Grid 12) := box29424_13_gram45_rightRows.map Grid.ofRows
theorem box29424_13_gram45_right_eq : splitChild? row29424Orientation.signs box29424_13_gram45_run0 0 0 0 8 (189293024215259) true = box29424_13_gram45_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
