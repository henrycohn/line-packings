module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box29424_14_start : Option (Grid 12) := box29424_14_startRows.map Grid.ofRows
theorem box29424_14_start_eq : (some (angleStart row29424Pattern row29424Cuts (208959985835573, 209329421742506))) = box29424_14_start := by decide +kernel

def box29424_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_14_gram0_run0 : Option (Grid 12) := box29424_14_gram0_run0Rows.map Grid.ofRows
theorem box29424_14_gram0_run0_eq : (box29424_14_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_14_gram0_run0 := by decide +kernel

theorem box29424_14_gram0_run : box29424_14_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_14_gram0_run0 :=
  box29424_14_gram0_run0_eq

def box29424_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram0_run0 0 0 0 8 (131755363813420) false).map Grid.toRows)
def box29424_14_gram0_left : Option (Grid 12) := box29424_14_gram0_leftRows.map Grid.ofRows
theorem box29424_14_gram0_left_eq : splitChild? row29424Orientation.signs box29424_14_gram0_run0 0 0 0 8 (131755363813420) false = box29424_14_gram0_left := by decide +kernel

def box29424_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram0_run0 0 0 0 8 (131755363813420) true).map Grid.toRows)
def box29424_14_gram0_right : Option (Grid 12) := box29424_14_gram0_rightRows.map Grid.ofRows
theorem box29424_14_gram0_right_eq : splitChild? row29424Orientation.signs box29424_14_gram0_run0 0 0 0 8 (131755363813420) true = box29424_14_gram0_right := by decide +kernel

theorem box29424_14_gram24_run : box29424_14_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_14_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_14_gram0_right

def box29424_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram0_right 0 0 2 4 (-102952171314187) false).map Grid.toRows)
def box29424_14_gram24_left : Option (Grid 12) := box29424_14_gram24_leftRows.map Grid.ofRows
theorem box29424_14_gram24_left_eq : splitChild? row29424Orientation.signs box29424_14_gram0_right 0 0 2 4 (-102952171314187) false = box29424_14_gram24_left := by decide +kernel

def box29424_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram0_right 0 0 2 4 (-102952171314187) true).map Grid.toRows)
def box29424_14_gram24_right : Option (Grid 12) := box29424_14_gram24_rightRows.map Grid.ofRows
theorem box29424_14_gram24_right_eq : splitChild? row29424Orientation.signs box29424_14_gram0_right 0 0 2 4 (-102952171314187) true = box29424_14_gram24_right := by decide +kernel

def box29424_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram24_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_14_gram25_run0 : Option (Grid 12) := box29424_14_gram25_run0Rows.map Grid.ofRows
theorem box29424_14_gram25_run0_eq : (box29424_14_gram24_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_14_gram25_run0 := by decide +kernel

theorem box29424_14_gram25_run : box29424_14_gram24_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_14_gram25_run0 :=
  box29424_14_gram25_run0_eq

def box29424_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram25_run0 0 0 0 8 (170542392777963) false).map Grid.toRows)
def box29424_14_gram25_left : Option (Grid 12) := box29424_14_gram25_leftRows.map Grid.ofRows
theorem box29424_14_gram25_left_eq : splitChild? row29424Orientation.signs box29424_14_gram25_run0 0 0 0 8 (170542392777963) false = box29424_14_gram25_left := by decide +kernel

def box29424_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram25_run0 0 0 0 8 (170542392777963) true).map Grid.toRows)
def box29424_14_gram25_right : Option (Grid 12) := box29424_14_gram25_rightRows.map Grid.ofRows
theorem box29424_14_gram25_right_eq : splitChild? row29424Orientation.signs box29424_14_gram25_run0 0 0 0 8 (170542392777963) true = box29424_14_gram25_right := by decide +kernel

theorem box29424_14_gram47_run : box29424_14_gram25_right.bind (run row29424Orientation.signs 0 0x0) = box29424_14_gram25_right :=
  run_from_zero row29424Orientation.signs 0 box29424_14_gram25_right

def box29424_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram25_right 0 0 2 4 (-134879941671468) false).map Grid.toRows)
def box29424_14_gram47_left : Option (Grid 12) := box29424_14_gram47_leftRows.map Grid.ofRows
theorem box29424_14_gram47_left_eq : splitChild? row29424Orientation.signs box29424_14_gram25_right 0 0 2 4 (-134879941671468) false = box29424_14_gram47_left := by decide +kernel

def box29424_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram25_right 0 0 2 4 (-134879941671468) true).map Grid.toRows)
def box29424_14_gram47_right : Option (Grid 12) := box29424_14_gram47_rightRows.map Grid.ofRows
theorem box29424_14_gram47_right_eq : splitChild? row29424Orientation.signs box29424_14_gram25_right 0 0 2 4 (-134879941671468) true = box29424_14_gram47_right := by decide +kernel

def box29424_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram47_right.bind (run row29424Orientation.signs 2 0x76426042))).map Grid.toRows)
def box29424_14_gram49_run0 : Option (Grid 12) := box29424_14_gram49_run0Rows.map Grid.ofRows
theorem box29424_14_gram49_run0_eq : (box29424_14_gram47_right.bind (run row29424Orientation.signs 2 0x76426042)) = box29424_14_gram49_run0 := by decide +kernel

theorem box29424_14_gram49_run : box29424_14_gram47_right.bind (run row29424Orientation.signs 2 0x76426042) = box29424_14_gram49_run0 :=
  box29424_14_gram49_run0_eq

def box29424_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram49_run0 0 0 0 8 (189935907260234) false).map Grid.toRows)
def box29424_14_gram49_left : Option (Grid 12) := box29424_14_gram49_leftRows.map Grid.ofRows
theorem box29424_14_gram49_left_eq : splitChild? row29424Orientation.signs box29424_14_gram49_run0 0 0 0 8 (189935907260234) false = box29424_14_gram49_left := by decide +kernel

def box29424_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram49_run0 0 0 0 8 (189935907260234) true).map Grid.toRows)
def box29424_14_gram49_right : Option (Grid 12) := box29424_14_gram49_rightRows.map Grid.ofRows
theorem box29424_14_gram49_right_eq : splitChild? row29424Orientation.signs box29424_14_gram49_run0 0 0 0 8 (189935907260234) true = box29424_14_gram49_right := by decide +kernel

def box29424_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram24_right.bind (run row29424Orientation.signs 1 0x8462))).map Grid.toRows)
def box29424_14_gram80_run0 : Option (Grid 12) := box29424_14_gram80_run0Rows.map Grid.ofRows
theorem box29424_14_gram80_run0_eq : (box29424_14_gram24_right.bind (run row29424Orientation.signs 1 0x8462)) = box29424_14_gram80_run0 := by decide +kernel

theorem box29424_14_gram80_run : box29424_14_gram24_right.bind (run row29424Orientation.signs 1 0x8462) = box29424_14_gram80_run0 :=
  box29424_14_gram80_run0_eq

def box29424_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram80_run0 0 0 0 8 (170542392777963) false).map Grid.toRows)
def box29424_14_gram80_left : Option (Grid 12) := box29424_14_gram80_leftRows.map Grid.ofRows
theorem box29424_14_gram80_left_eq : splitChild? row29424Orientation.signs box29424_14_gram80_run0 0 0 0 8 (170542392777963) false = box29424_14_gram80_left := by decide +kernel

def box29424_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram80_run0 0 0 0 8 (170542392777963) true).map Grid.toRows)
def box29424_14_gram80_right : Option (Grid 12) := box29424_14_gram80_rightRows.map Grid.ofRows
theorem box29424_14_gram80_right_eq : splitChild? row29424Orientation.signs box29424_14_gram80_run0 0 0 0 8 (170542392777963) true = box29424_14_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
