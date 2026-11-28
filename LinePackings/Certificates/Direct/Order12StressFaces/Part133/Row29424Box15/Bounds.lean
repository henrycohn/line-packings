module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box29424_15_start : Option (Grid 12) := box29424_15_startRows.map Grid.ofRows
theorem box29424_15_start_eq : (some (angleStart row29424Pattern row29424Cuts (209329421742506, 209698857649439))) = box29424_15_start := by decide +kernel

def box29424_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_start.bind (run row29424Orientation.signs 3 0xb26171407130))).map Grid.toRows)
def box29424_15_gram0_run0 : Option (Grid 12) := box29424_15_gram0_run0Rows.map Grid.ofRows
theorem box29424_15_gram0_run0_eq : (box29424_15_start.bind (run row29424Orientation.signs 3 0xb26171407130)) = box29424_15_gram0_run0 := by decide +kernel

theorem box29424_15_gram0_run : box29424_15_start.bind (run row29424Orientation.signs 3 0xb26171407130) = box29424_15_gram0_run0 :=
  box29424_15_gram0_run0_eq

def box29424_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram0_run0 0 0 0 8 (133213950030432) false).map Grid.toRows)
def box29424_15_gram0_left : Option (Grid 12) := box29424_15_gram0_leftRows.map Grid.ofRows
theorem box29424_15_gram0_left_eq : splitChild? row29424Orientation.signs box29424_15_gram0_run0 0 0 0 8 (133213950030432) false = box29424_15_gram0_left := by decide +kernel

def box29424_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram0_run0 0 0 0 8 (133213950030432) true).map Grid.toRows)
def box29424_15_gram0_right : Option (Grid 12) := box29424_15_gram0_rightRows.map Grid.ofRows
theorem box29424_15_gram0_right_eq : splitChild? row29424Orientation.signs box29424_15_gram0_run0 0 0 0 8 (133213950030432) true = box29424_15_gram0_right := by decide +kernel

theorem box29424_15_gram24_run : box29424_15_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_15_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_15_gram0_right

def box29424_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram0_right 0 0 2 4 (-103029141818870) false).map Grid.toRows)
def box29424_15_gram24_left : Option (Grid 12) := box29424_15_gram24_leftRows.map Grid.ofRows
theorem box29424_15_gram24_left_eq : splitChild? row29424Orientation.signs box29424_15_gram0_right 0 0 2 4 (-103029141818870) false = box29424_15_gram24_left := by decide +kernel

def box29424_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram0_right 0 0 2 4 (-103029141818870) true).map Grid.toRows)
def box29424_15_gram24_right : Option (Grid 12) := box29424_15_gram24_rightRows.map Grid.ofRows
theorem box29424_15_gram24_right_eq : splitChild? row29424Orientation.signs box29424_15_gram0_right 0 0 2 4 (-103029141818870) true = box29424_15_gram24_right := by decide +kernel

def box29424_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram24_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_15_gram25_run0 : Option (Grid 12) := box29424_15_gram25_run0Rows.map Grid.ofRows
theorem box29424_15_gram25_run0_eq : (box29424_15_gram24_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_15_gram25_run0 := by decide +kernel

theorem box29424_15_gram25_run : box29424_15_gram24_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_15_gram25_run0 :=
  box29424_15_gram25_run0_eq

def box29424_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram25_run0 0 0 0 8 (171456403839935) false).map Grid.toRows)
def box29424_15_gram25_left : Option (Grid 12) := box29424_15_gram25_leftRows.map Grid.ofRows
theorem box29424_15_gram25_left_eq : splitChild? row29424Orientation.signs box29424_15_gram25_run0 0 0 0 8 (171456403839935) false = box29424_15_gram25_left := by decide +kernel

def box29424_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram25_run0 0 0 0 8 (171456403839935) true).map Grid.toRows)
def box29424_15_gram25_right : Option (Grid 12) := box29424_15_gram25_rightRows.map Grid.ofRows
theorem box29424_15_gram25_right_eq : splitChild? row29424Orientation.signs box29424_15_gram25_run0 0 0 0 8 (171456403839935) true = box29424_15_gram25_right := by decide +kernel

theorem box29424_15_gram47_run : box29424_15_gram25_right.bind (run row29424Orientation.signs 0 0x0) = box29424_15_gram25_right :=
  run_from_zero row29424Orientation.signs 0 box29424_15_gram25_right

def box29424_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram25_right 0 0 2 4 (-134346991464426) false).map Grid.toRows)
def box29424_15_gram47_left : Option (Grid 12) := box29424_15_gram47_leftRows.map Grid.ofRows
theorem box29424_15_gram47_left_eq : splitChild? row29424Orientation.signs box29424_15_gram25_right 0 0 2 4 (-134346991464426) false = box29424_15_gram47_left := by decide +kernel

def box29424_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram25_right 0 0 2 4 (-134346991464426) true).map Grid.toRows)
def box29424_15_gram47_right : Option (Grid 12) := box29424_15_gram47_rightRows.map Grid.ofRows
theorem box29424_15_gram47_right_eq : splitChild? row29424Orientation.signs box29424_15_gram25_right 0 0 2 4 (-134346991464426) true = box29424_15_gram47_right := by decide +kernel

def box29424_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram47_right.bind (run row29424Orientation.signs 2 0x76426042))).map Grid.toRows)
def box29424_15_gram49_run0 : Option (Grid 12) := box29424_15_gram49_run0Rows.map Grid.ofRows
theorem box29424_15_gram49_run0_eq : (box29424_15_gram47_right.bind (run row29424Orientation.signs 2 0x76426042)) = box29424_15_gram49_run0 := by decide +kernel

theorem box29424_15_gram49_run : box29424_15_gram47_right.bind (run row29424Orientation.signs 2 0x76426042) = box29424_15_gram49_run0 :=
  box29424_15_gram49_run0_eq

def box29424_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram49_run0 0 0 0 8 (190577630744687) false).map Grid.toRows)
def box29424_15_gram49_left : Option (Grid 12) := box29424_15_gram49_leftRows.map Grid.ofRows
theorem box29424_15_gram49_left_eq : splitChild? row29424Orientation.signs box29424_15_gram49_run0 0 0 0 8 (190577630744687) false = box29424_15_gram49_left := by decide +kernel

def box29424_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram49_run0 0 0 0 8 (190577630744687) true).map Grid.toRows)
def box29424_15_gram49_right : Option (Grid 12) := box29424_15_gram49_rightRows.map Grid.ofRows
theorem box29424_15_gram49_right_eq : splitChild? row29424Orientation.signs box29424_15_gram49_run0 0 0 0 8 (190577630744687) true = box29424_15_gram49_right := by decide +kernel

def box29424_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram49_right.bind (run row29424Orientation.signs 2 0x81308320))).map Grid.toRows)
def box29424_15_gram63_run0 : Option (Grid 12) := box29424_15_gram63_run0Rows.map Grid.ofRows
theorem box29424_15_gram63_run0_eq : (box29424_15_gram49_right.bind (run row29424Orientation.signs 2 0x81308320)) = box29424_15_gram63_run0 := by decide +kernel

theorem box29424_15_gram63_run : box29424_15_gram49_right.bind (run row29424Orientation.signs 2 0x81308320) = box29424_15_gram63_run0 :=
  box29424_15_gram63_run0_eq

def box29424_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram63_run0 0 0 2 4 (-118688066641648) false).map Grid.toRows)
def box29424_15_gram63_left : Option (Grid 12) := box29424_15_gram63_leftRows.map Grid.ofRows
theorem box29424_15_gram63_left_eq : splitChild? row29424Orientation.signs box29424_15_gram63_run0 0 0 2 4 (-118688066641648) false = box29424_15_gram63_left := by decide +kernel

def box29424_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram63_run0 0 0 2 4 (-118688066641648) true).map Grid.toRows)
def box29424_15_gram63_right : Option (Grid 12) := box29424_15_gram63_rightRows.map Grid.ofRows
theorem box29424_15_gram63_right_eq : splitChild? row29424Orientation.signs box29424_15_gram63_run0 0 0 2 4 (-118688066641648) true = box29424_15_gram63_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
