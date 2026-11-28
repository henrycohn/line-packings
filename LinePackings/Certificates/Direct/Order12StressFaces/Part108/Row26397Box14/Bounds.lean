module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26397_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box26397_14_start : Option (Grid 12) := box26397_14_startRows.map Grid.ofRows
theorem box26397_14_start_eq : (some (angleStart row26397Pattern row26397Cuts (208959985835573, 209329421742506))) = box26397_14_start := by decide +kernel

def box26397_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_start.bind (run row26397Orientation.signs 12 0x216075a971b8b165a78495a3a043904386b1b2615261b061))).map Grid.toRows)
def box26397_14_gram0_run0 : Option (Grid 12) := box26397_14_gram0_run0Rows.map Grid.ofRows
theorem box26397_14_gram0_run0_eq : (box26397_14_start.bind (run row26397Orientation.signs 12 0x216075a971b8b165a78495a3a043904386b1b2615261b061)) = box26397_14_gram0_run0 := by decide +kernel

theorem box26397_14_gram0_run : box26397_14_start.bind (run row26397Orientation.signs 12 0x216075a971b8b165a78495a3a043904386b1b2615261b061) = box26397_14_gram0_run0 :=
  box26397_14_gram0_run0_eq

def box26397_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram0_run0 0 0 4 7 (-119053892000608) false).map Grid.toRows)
def box26397_14_gram0_left : Option (Grid 12) := box26397_14_gram0_leftRows.map Grid.ofRows
theorem box26397_14_gram0_left_eq : splitChild? row26397Orientation.signs box26397_14_gram0_run0 0 0 4 7 (-119053892000608) false = box26397_14_gram0_left := by decide +kernel

def box26397_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram0_run0 0 0 4 7 (-119053892000608) true).map Grid.toRows)
def box26397_14_gram0_right : Option (Grid 12) := box26397_14_gram0_rightRows.map Grid.ofRows
theorem box26397_14_gram0_right_eq : splitChild? row26397Orientation.signs box26397_14_gram0_run0 0 0 4 7 (-119053892000608) true = box26397_14_gram0_right := by decide +kernel

theorem box26397_14_gram22_run : box26397_14_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram0_right

def box26397_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram0_right 0 0 2 4 (-105259794800009) false).map Grid.toRows)
def box26397_14_gram22_left : Option (Grid 12) := box26397_14_gram22_leftRows.map Grid.ofRows
theorem box26397_14_gram22_left_eq : splitChild? row26397Orientation.signs box26397_14_gram0_right 0 0 2 4 (-105259794800009) false = box26397_14_gram22_left := by decide +kernel

def box26397_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram0_right 0 0 2 4 (-105259794800009) true).map Grid.toRows)
def box26397_14_gram22_right : Option (Grid 12) := box26397_14_gram22_rightRows.map Grid.ofRows
theorem box26397_14_gram22_right_eq : splitChild? row26397Orientation.signs box26397_14_gram0_right 0 0 2 4 (-105259794800009) true = box26397_14_gram22_right := by decide +kernel

def box26397_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram22_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26397_14_gram23_run0 : Option (Grid 12) := box26397_14_gram23_run0Rows.map Grid.ofRows
theorem box26397_14_gram23_run0_eq : (box26397_14_gram22_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_14_gram23_run0 := by decide +kernel

theorem box26397_14_gram23_run : box26397_14_gram22_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_14_gram23_run0 :=
  box26397_14_gram23_run0_eq

def box26397_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram23_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
def box26397_14_gram23_left : Option (Grid 12) := box26397_14_gram23_leftRows.map Grid.ofRows
theorem box26397_14_gram23_left_eq : splitChild? row26397Orientation.signs box26397_14_gram23_run0 0 0 4 7 (-73916127129659) false = box26397_14_gram23_left := by decide +kernel

def box26397_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram23_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
def box26397_14_gram23_right : Option (Grid 12) := box26397_14_gram23_rightRows.map Grid.ofRows
theorem box26397_14_gram23_right_eq : splitChild? row26397Orientation.signs box26397_14_gram23_run0 0 0 4 7 (-73916127129659) true = box26397_14_gram23_right := by decide +kernel

def box26397_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram23_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
def box26397_14_gram24_run0 : Option (Grid 12) := box26397_14_gram24_run0Rows.map Grid.ofRows
theorem box26397_14_gram24_run0_eq : (box26397_14_gram23_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_14_gram24_run0 := by decide +kernel

theorem box26397_14_gram24_run : box26397_14_gram23_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_14_gram24_run0 :=
  box26397_14_gram24_run0_eq

def box26397_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram24_run0 0 0 2 4 (-136230447010894) false).map Grid.toRows)
def box26397_14_gram24_left : Option (Grid 12) := box26397_14_gram24_leftRows.map Grid.ofRows
theorem box26397_14_gram24_left_eq : splitChild? row26397Orientation.signs box26397_14_gram24_run0 0 0 2 4 (-136230447010894) false = box26397_14_gram24_left := by decide +kernel

def box26397_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram24_run0 0 0 2 4 (-136230447010894) true).map Grid.toRows)
def box26397_14_gram24_right : Option (Grid 12) := box26397_14_gram24_rightRows.map Grid.ofRows
theorem box26397_14_gram24_right_eq : splitChild? row26397Orientation.signs box26397_14_gram24_run0 0 0 2 4 (-136230447010894) true = box26397_14_gram24_right := by decide +kernel

theorem box26397_14_gram26_run : box26397_14_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram24_right

def box26397_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram24_right 0 0 4 7 (-96485009565134) false).map Grid.toRows)
def box26397_14_gram26_left : Option (Grid 12) := box26397_14_gram26_leftRows.map Grid.ofRows
theorem box26397_14_gram26_left_eq : splitChild? row26397Orientation.signs box26397_14_gram24_right 0 0 4 7 (-96485009565134) false = box26397_14_gram26_left := by decide +kernel

def box26397_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram24_right 0 0 4 7 (-96485009565134) true).map Grid.toRows)
def box26397_14_gram26_right : Option (Grid 12) := box26397_14_gram26_rightRows.map Grid.ofRows
theorem box26397_14_gram26_right_eq : splitChild? row26397Orientation.signs box26397_14_gram24_right 0 0 4 7 (-96485009565134) true = box26397_14_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
