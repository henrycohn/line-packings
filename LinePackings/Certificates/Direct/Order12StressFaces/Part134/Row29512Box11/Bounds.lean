module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box29512_11_start : Option (Grid 12) := box29512_11_startRows.map Grid.ofRows
theorem box29512_11_start_eq : (some (angleStart row29512Pattern row29512Cuts (207851678114774, 208221114021707))) = box29512_11_start := by decide +kernel

def box29512_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_start.bind (run row29512Orientation.signs 11 0xa740a98654a3a253a153a04342703270734071407310))).map Grid.toRows)
def box29512_11_gram0_run0 : Option (Grid 12) := box29512_11_gram0_run0Rows.map Grid.ofRows
theorem box29512_11_gram0_run0_eq : (box29512_11_start.bind (run row29512Orientation.signs 11 0xa740a98654a3a253a153a04342703270734071407310)) = box29512_11_gram0_run0 := by decide +kernel

theorem box29512_11_gram0_run : box29512_11_start.bind (run row29512Orientation.signs 11 0xa740a98654a3a253a153a04342703270734071407310) = box29512_11_gram0_run0 :=
  box29512_11_gram0_run0_eq

def box29512_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_run0 0 0 4 8 (-116858542213403) false).map Grid.toRows)
def box29512_11_gram0_left : Option (Grid 12) := box29512_11_gram0_leftRows.map Grid.ofRows
theorem box29512_11_gram0_left_eq : splitChild? row29512Orientation.signs box29512_11_gram0_run0 0 0 4 8 (-116858542213403) false = box29512_11_gram0_left := by decide +kernel

def box29512_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_run0 0 0 4 8 (-116858542213403) true).map Grid.toRows)
def box29512_11_gram0_right : Option (Grid 12) := box29512_11_gram0_rightRows.map Grid.ofRows
theorem box29512_11_gram0_right_eq : splitChild? row29512Orientation.signs box29512_11_gram0_run0 0 0 4 8 (-116858542213403) true = box29512_11_gram0_right := by decide +kernel

theorem box29512_11_gram46_run : box29512_11_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram0_right

def box29512_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_right 0 0 0 8 (118922601472234) false).map Grid.toRows)
def box29512_11_gram46_left : Option (Grid 12) := box29512_11_gram46_leftRows.map Grid.ofRows
theorem box29512_11_gram46_left_eq : splitChild? row29512Orientation.signs box29512_11_gram0_right 0 0 0 8 (118922601472234) false = box29512_11_gram46_left := by decide +kernel

def box29512_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_right 0 0 0 8 (118922601472234) true).map Grid.toRows)
def box29512_11_gram46_right : Option (Grid 12) := box29512_11_gram46_rightRows.map Grid.ofRows
theorem box29512_11_gram46_right_eq : splitChild? row29512Orientation.signs box29512_11_gram0_right 0 0 0 8 (118922601472234) true = box29512_11_gram46_right := by decide +kernel

theorem box29512_11_gram54_run : box29512_11_gram46_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram46_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram46_right

def box29512_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram46_right 0 0 4 8 (-71177256309251) false).map Grid.toRows)
def box29512_11_gram54_left : Option (Grid 12) := box29512_11_gram54_leftRows.map Grid.ofRows
theorem box29512_11_gram54_left_eq : splitChild? row29512Orientation.signs box29512_11_gram46_right 0 0 4 8 (-71177256309251) false = box29512_11_gram54_left := by decide +kernel

def box29512_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram46_right 0 0 4 8 (-71177256309251) true).map Grid.toRows)
def box29512_11_gram54_right : Option (Grid 12) := box29512_11_gram54_rightRows.map Grid.ofRows
theorem box29512_11_gram54_right_eq : splitChild? row29512Orientation.signs box29512_11_gram46_right 0 0 4 8 (-71177256309251) true = box29512_11_gram54_right := by decide +kernel

theorem box29512_11_gram55_run : box29512_11_gram54_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram54_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram54_left

def box29512_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram54_left 0 0 0 8 (163571857746970) false).map Grid.toRows)
def box29512_11_gram55_left : Option (Grid 12) := box29512_11_gram55_leftRows.map Grid.ofRows
theorem box29512_11_gram55_left_eq : splitChild? row29512Orientation.signs box29512_11_gram54_left 0 0 0 8 (163571857746970) false = box29512_11_gram55_left := by decide +kernel

def box29512_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram54_left 0 0 0 8 (163571857746970) true).map Grid.toRows)
def box29512_11_gram55_right : Option (Grid 12) := box29512_11_gram55_rightRows.map Grid.ofRows
theorem box29512_11_gram55_right_eq : splitChild? row29512Orientation.signs box29512_11_gram54_left 0 0 0 8 (163571857746970) true = box29512_11_gram55_right := by decide +kernel

def box29512_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram55_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_11_gram65_run0 : Option (Grid 12) := box29512_11_gram65_run0Rows.map Grid.ofRows
theorem box29512_11_gram65_run0_eq : (box29512_11_gram55_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_11_gram65_run0 := by decide +kernel

theorem box29512_11_gram65_run : box29512_11_gram55_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_11_gram65_run0 :=
  box29512_11_gram65_run0_eq

def box29512_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_run0 0 0 4 8 (-94017899261327) false).map Grid.toRows)
def box29512_11_gram65_left : Option (Grid 12) := box29512_11_gram65_leftRows.map Grid.ofRows
theorem box29512_11_gram65_left_eq : splitChild? row29512Orientation.signs box29512_11_gram65_run0 0 0 4 8 (-94017899261327) false = box29512_11_gram65_left := by decide +kernel

def box29512_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_run0 0 0 4 8 (-94017899261327) true).map Grid.toRows)
def box29512_11_gram65_right : Option (Grid 12) := box29512_11_gram65_rightRows.map Grid.ofRows
theorem box29512_11_gram65_right_eq : splitChild? row29512Orientation.signs box29512_11_gram65_run0 0 0 4 8 (-94017899261327) true = box29512_11_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
