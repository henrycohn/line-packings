module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box17549_12_start : Option (Grid 12) := box17549_12_startRows.map Grid.ofRows
theorem box17549_12_start_eq : (some (angleStart row17549Pattern row17549Cuts (208221114021707, 208590549928640))) = box17549_12_start := by decide +kernel

theorem box17549_12_gram0_run : box17549_12_start.bind (run row17549Orientation.signs 0 0x0) = box17549_12_start :=
  run_from_zero row17549Orientation.signs 0 box17549_12_start

def box17549_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_start 0 0 1 5 (119621583717204) false).map Grid.toRows)
def box17549_12_gram0_left : Option (Grid 12) := box17549_12_gram0_leftRows.map Grid.ofRows
theorem box17549_12_gram0_left_eq : splitChild? row17549Orientation.signs box17549_12_start 0 0 1 5 (119621583717204) false = box17549_12_gram0_left := by decide +kernel

def box17549_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_start 0 0 1 5 (119621583717204) true).map Grid.toRows)
def box17549_12_gram0_right : Option (Grid 12) := box17549_12_gram0_rightRows.map Grid.ofRows
theorem box17549_12_gram0_right_eq : splitChild? row17549Orientation.signs box17549_12_start 0 0 1 5 (119621583717204) true = box17549_12_gram0_right := by decide +kernel

def box17549_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2))).map Grid.toRows)
def box17549_12_gram4_run0 : Option (Grid 12) := box17549_12_gram4_run0Rows.map Grid.ofRows
theorem box17549_12_gram4_run0_eq : (box17549_12_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2)) = box17549_12_gram4_run0 := by decide +kernel

theorem box17549_12_gram4_run : box17549_12_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2) = box17549_12_gram4_run0 :=
  box17549_12_gram4_run0_eq

def box17549_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram4_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
def box17549_12_gram4_left : Option (Grid 12) := box17549_12_gram4_leftRows.map Grid.ofRows
theorem box17549_12_gram4_left_eq : splitChild? row17549Orientation.signs box17549_12_gram4_run0 0 0 1 2 (90789704607014) false = box17549_12_gram4_left := by decide +kernel

def box17549_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram4_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
def box17549_12_gram4_right : Option (Grid 12) := box17549_12_gram4_rightRows.map Grid.ofRows
theorem box17549_12_gram4_right_eq : splitChild? row17549Orientation.signs box17549_12_gram4_run0 0 0 1 2 (90789704607014) true = box17549_12_gram4_right := by decide +kernel

def box17549_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241))).map Grid.toRows)
def box17549_12_gram5_run0 : Option (Grid 12) := box17549_12_gram5_run0Rows.map Grid.ofRows
theorem box17549_12_gram5_run0_eq : (box17549_12_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241)) = box17549_12_gram5_run0 := by decide +kernel

theorem box17549_12_gram5_run : box17549_12_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241) = box17549_12_gram5_run0 :=
  box17549_12_gram5_run0_eq

def box17549_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram5_run0 0 0 1 5 (164106066822922) false).map Grid.toRows)
def box17549_12_gram5_left : Option (Grid 12) := box17549_12_gram5_leftRows.map Grid.ofRows
theorem box17549_12_gram5_left_eq : splitChild? row17549Orientation.signs box17549_12_gram5_run0 0 0 1 5 (164106066822922) false = box17549_12_gram5_left := by decide +kernel

def box17549_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram5_run0 0 0 1 5 (164106066822922) true).map Grid.toRows)
def box17549_12_gram5_right : Option (Grid 12) := box17549_12_gram5_rightRows.map Grid.ofRows
theorem box17549_12_gram5_right_eq : splitChild? row17549Orientation.signs box17549_12_gram5_run0 0 0 1 5 (164106066822922) true = box17549_12_gram5_right := by decide +kernel

theorem box17549_12_gram17_run : box17549_12_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_12_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_12_gram5_right

def box17549_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram5_right 0 0 1 2 (60472846430815) false).map Grid.toRows)
def box17549_12_gram17_left : Option (Grid 12) := box17549_12_gram17_leftRows.map Grid.ofRows
theorem box17549_12_gram17_left_eq : splitChild? row17549Orientation.signs box17549_12_gram5_right 0 0 1 2 (60472846430815) false = box17549_12_gram17_left := by decide +kernel

def box17549_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram5_right 0 0 1 2 (60472846430815) true).map Grid.toRows)
def box17549_12_gram17_right : Option (Grid 12) := box17549_12_gram17_rightRows.map Grid.ofRows
theorem box17549_12_gram17_right_eq : splitChild? row17549Orientation.signs box17549_12_gram5_right 0 0 1 2 (60472846430815) true = box17549_12_gram17_right := by decide +kernel

def box17549_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram17_right.bind (run row17549Orientation.signs 3 0x432150213210))).map Grid.toRows)
def box17549_12_gram21_run0 : Option (Grid 12) := box17549_12_gram21_run0Rows.map Grid.ofRows
theorem box17549_12_gram21_run0_eq : (box17549_12_gram17_right.bind (run row17549Orientation.signs 3 0x432150213210)) = box17549_12_gram21_run0 := by decide +kernel

theorem box17549_12_gram21_run : box17549_12_gram17_right.bind (run row17549Orientation.signs 3 0x432150213210) = box17549_12_gram21_run0 :=
  box17549_12_gram21_run0_eq

def box17549_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram21_run0 0 0 1 5 (186348308375781) false).map Grid.toRows)
def box17549_12_gram21_left : Option (Grid 12) := box17549_12_gram21_leftRows.map Grid.ofRows
theorem box17549_12_gram21_left_eq : splitChild? row17549Orientation.signs box17549_12_gram21_run0 0 0 1 5 (186348308375781) false = box17549_12_gram21_left := by decide +kernel

def box17549_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram21_run0 0 0 1 5 (186348308375781) true).map Grid.toRows)
def box17549_12_gram21_right : Option (Grid 12) := box17549_12_gram21_rightRows.map Grid.ofRows
theorem box17549_12_gram21_right_eq : splitChild? row17549Orientation.signs box17549_12_gram21_run0 0 0 1 5 (186348308375781) true = box17549_12_gram21_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
