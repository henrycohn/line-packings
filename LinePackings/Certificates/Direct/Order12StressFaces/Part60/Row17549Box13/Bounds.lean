module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box17549_13_start : Option (Grid 12) := box17549_13_startRows.map Grid.ofRows
theorem box17549_13_start_eq : (some (angleStart row17549Pattern row17549Cuts (208590549928640, 208959985835573))) = box17549_13_start := by decide +kernel

def box17549_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_start.bind (run row17549Orientation.signs 1 0xb062))).map Grid.toRows)
def box17549_13_gram0_run0 : Option (Grid 12) := box17549_13_gram0_run0Rows.map Grid.ofRows
theorem box17549_13_gram0_run0_eq : (box17549_13_start.bind (run row17549Orientation.signs 1 0xb062)) = box17549_13_gram0_run0 := by decide +kernel

theorem box17549_13_gram0_run : box17549_13_start.bind (run row17549Orientation.signs 1 0xb062) = box17549_13_gram0_run0 :=
  box17549_13_gram0_run0_eq

def box17549_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram0_run0 0 0 1 5 (120321873988820) false).map Grid.toRows)
def box17549_13_gram0_left : Option (Grid 12) := box17549_13_gram0_leftRows.map Grid.ofRows
theorem box17549_13_gram0_left_eq : splitChild? row17549Orientation.signs box17549_13_gram0_run0 0 0 1 5 (120321873988820) false = box17549_13_gram0_left := by decide +kernel

def box17549_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram0_run0 0 0 1 5 (120321873988820) true).map Grid.toRows)
def box17549_13_gram0_right : Option (Grid 12) := box17549_13_gram0_rightRows.map Grid.ofRows
theorem box17549_13_gram0_right_eq : splitChild? row17549Orientation.signs box17549_13_gram0_run0 0 0 1 5 (120321873988820) true = box17549_13_gram0_right := by decide +kernel

def box17549_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram0_right.bind (run row17549Orientation.signs 1 0x4265))).map Grid.toRows)
def box17549_13_gram4_run0 : Option (Grid 12) := box17549_13_gram4_run0Rows.map Grid.ofRows
theorem box17549_13_gram4_run0_eq : (box17549_13_gram0_right.bind (run row17549Orientation.signs 1 0x4265)) = box17549_13_gram4_run0 := by decide +kernel

theorem box17549_13_gram4_run : box17549_13_gram0_right.bind (run row17549Orientation.signs 1 0x4265) = box17549_13_gram4_run0 :=
  box17549_13_gram4_run0_eq

def box17549_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram4_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
def box17549_13_gram4_left : Option (Grid 12) := box17549_13_gram4_leftRows.map Grid.ofRows
theorem box17549_13_gram4_left_eq : splitChild? row17549Orientation.signs box17549_13_gram4_run0 0 0 1 2 (91611540559708) false = box17549_13_gram4_left := by decide +kernel

def box17549_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram4_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
def box17549_13_gram4_right : Option (Grid 12) := box17549_13_gram4_rightRows.map Grid.ofRows
theorem box17549_13_gram4_right_eq : splitChild? row17549Orientation.signs box17549_13_gram4_run0 0 0 1 2 (91611540559708) true = box17549_13_gram4_right := by decide +kernel

def box17549_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram4_left.bind (run row17549Orientation.signs 2 0x40313210))).map Grid.toRows)
def box17549_13_gram5_run0 : Option (Grid 12) := box17549_13_gram5_run0Rows.map Grid.ofRows
theorem box17549_13_gram5_run0_eq : (box17549_13_gram4_left.bind (run row17549Orientation.signs 2 0x40313210)) = box17549_13_gram5_run0 := by decide +kernel

theorem box17549_13_gram5_run : box17549_13_gram4_left.bind (run row17549Orientation.signs 2 0x40313210) = box17549_13_gram5_run0 :=
  box17549_13_gram5_run0_eq

def box17549_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram5_run0 0 0 1 5 (164640929912196) false).map Grid.toRows)
def box17549_13_gram5_left : Option (Grid 12) := box17549_13_gram5_leftRows.map Grid.ofRows
theorem box17549_13_gram5_left_eq : splitChild? row17549Orientation.signs box17549_13_gram5_run0 0 0 1 5 (164640929912196) false = box17549_13_gram5_left := by decide +kernel

def box17549_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram5_run0 0 0 1 5 (164640929912196) true).map Grid.toRows)
def box17549_13_gram5_right : Option (Grid 12) := box17549_13_gram5_rightRows.map Grid.ofRows
theorem box17549_13_gram5_right_eq : splitChild? row17549Orientation.signs box17549_13_gram5_run0 0 0 1 5 (164640929912196) true = box17549_13_gram5_right := by decide +kernel

theorem box17549_13_gram19_run : box17549_13_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_13_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_13_gram5_right

def box17549_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram5_right 0 0 1 2 (61286407895862) false).map Grid.toRows)
def box17549_13_gram19_left : Option (Grid 12) := box17549_13_gram19_leftRows.map Grid.ofRows
theorem box17549_13_gram19_left_eq : splitChild? row17549Orientation.signs box17549_13_gram5_right 0 0 1 2 (61286407895862) false = box17549_13_gram19_left := by decide +kernel

def box17549_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram5_right 0 0 1 2 (61286407895862) true).map Grid.toRows)
def box17549_13_gram19_right : Option (Grid 12) := box17549_13_gram19_rightRows.map Grid.ofRows
theorem box17549_13_gram19_right_eq : splitChild? row17549Orientation.signs box17549_13_gram5_right 0 0 1 2 (61286407895862) true = box17549_13_gram19_right := by decide +kernel

def box17549_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram19_right.bind (run row17549Orientation.signs 1 0x3210))).map Grid.toRows)
def box17549_13_gram25_run0 : Option (Grid 12) := box17549_13_gram25_run0Rows.map Grid.ofRows
theorem box17549_13_gram25_run0_eq : (box17549_13_gram19_right.bind (run row17549Orientation.signs 1 0x3210)) = box17549_13_gram25_run0 := by decide +kernel

theorem box17549_13_gram25_run : box17549_13_gram19_right.bind (run row17549Orientation.signs 1 0x3210) = box17549_13_gram25_run0 :=
  box17549_13_gram25_run0_eq

def box17549_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram25_run0 0 0 1 5 (186800457873884) false).map Grid.toRows)
def box17549_13_gram25_left : Option (Grid 12) := box17549_13_gram25_leftRows.map Grid.ofRows
theorem box17549_13_gram25_left_eq : splitChild? row17549Orientation.signs box17549_13_gram25_run0 0 0 1 5 (186800457873884) false = box17549_13_gram25_left := by decide +kernel

def box17549_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram25_run0 0 0 1 5 (186800457873884) true).map Grid.toRows)
def box17549_13_gram25_right : Option (Grid 12) := box17549_13_gram25_rightRows.map Grid.ofRows
theorem box17549_13_gram25_right_eq : splitChild? row17549Orientation.signs box17549_13_gram25_run0 0 0 1 5 (186800457873884) true = box17549_13_gram25_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
