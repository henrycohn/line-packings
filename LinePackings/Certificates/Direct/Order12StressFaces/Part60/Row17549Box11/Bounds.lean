module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box17549_11_start : Option (Grid 12) := box17549_11_startRows.map Grid.ofRows
theorem box17549_11_start_eq : (some (angleStart row17549Pattern row17549Cuts (207851678114774, 208221114021707))) = box17549_11_start := by decide +kernel

theorem box17549_11_gram0_run : box17549_11_start.bind (run row17549Orientation.signs 0 0x0) = box17549_11_start :=
  run_from_zero row17549Orientation.signs 0 box17549_11_start

def box17549_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_start 0 0 1 5 (118922601472234) false).map Grid.toRows)
def box17549_11_gram0_left : Option (Grid 12) := box17549_11_gram0_leftRows.map Grid.ofRows
theorem box17549_11_gram0_left_eq : splitChild? row17549Orientation.signs box17549_11_start 0 0 1 5 (118922601472234) false = box17549_11_gram0_left := by decide +kernel

def box17549_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_start 0 0 1 5 (118922601472234) true).map Grid.toRows)
def box17549_11_gram0_right : Option (Grid 12) := box17549_11_gram0_rightRows.map Grid.ofRows
theorem box17549_11_gram0_right_eq : splitChild? row17549Orientation.signs box17549_11_start 0 0 1 5 (118922601472234) true = box17549_11_gram0_right := by decide +kernel

def box17549_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2))).map Grid.toRows)
def box17549_11_gram4_run0 : Option (Grid 12) := box17549_11_gram4_run0Rows.map Grid.ofRows
theorem box17549_11_gram4_run0_eq : (box17549_11_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2)) = box17549_11_gram4_run0 := by decide +kernel

theorem box17549_11_gram4_run : box17549_11_gram0_right.bind (run row17549Orientation.signs 2 0x426564b2) = box17549_11_gram4_run0 :=
  box17549_11_gram4_run0_eq

def box17549_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram4_run0 0 0 1 2 (89969324970444) false).map Grid.toRows)
def box17549_11_gram4_left : Option (Grid 12) := box17549_11_gram4_leftRows.map Grid.ofRows
theorem box17549_11_gram4_left_eq : splitChild? row17549Orientation.signs box17549_11_gram4_run0 0 0 1 2 (89969324970444) false = box17549_11_gram4_left := by decide +kernel

def box17549_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram4_run0 0 0 1 2 (89969324970444) true).map Grid.toRows)
def box17549_11_gram4_right : Option (Grid 12) := box17549_11_gram4_rightRows.map Grid.ofRows
theorem box17549_11_gram4_right_eq : splitChild? row17549Orientation.signs box17549_11_gram4_run0 0 0 1 2 (89969324970444) true = box17549_11_gram4_right := by decide +kernel

def box17549_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241))).map Grid.toRows)
def box17549_11_gram5_run0 : Option (Grid 12) := box17549_11_gram5_run0Rows.map Grid.ofRows
theorem box17549_11_gram5_run0_eq : (box17549_11_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241)) = box17549_11_gram5_run0 := by decide +kernel

theorem box17549_11_gram5_run : box17549_11_gram4_left.bind (run row17549Orientation.signs 3 0x426564b23241) = box17549_11_gram5_run0 :=
  box17549_11_gram5_run0_eq

def box17549_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram5_run0 0 0 1 5 (163571857746970) false).map Grid.toRows)
def box17549_11_gram5_left : Option (Grid 12) := box17549_11_gram5_leftRows.map Grid.ofRows
theorem box17549_11_gram5_left_eq : splitChild? row17549Orientation.signs box17549_11_gram5_run0 0 0 1 5 (163571857746970) false = box17549_11_gram5_left := by decide +kernel

def box17549_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram5_run0 0 0 1 5 (163571857746970) true).map Grid.toRows)
def box17549_11_gram5_right : Option (Grid 12) := box17549_11_gram5_rightRows.map Grid.ofRows
theorem box17549_11_gram5_right_eq : splitChild? row17549Orientation.signs box17549_11_gram5_run0 0 0 1 5 (163571857746970) true = box17549_11_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
