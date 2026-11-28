module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box29512_12_start : Option (Grid 12) := box29512_12_startRows.map Grid.ofRows
theorem box29512_12_start_eq : (some (angleStart row29512Pattern row29512Cuts (208221114021707, 208590549928640))) = box29512_12_start := by decide +kernel

def box29512_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_start.bind (run row29512Orientation.signs 10 0xa740ba86a986a153a04342703270734071407310))).map Grid.toRows)
def box29512_12_gram0_run0 : Option (Grid 12) := box29512_12_gram0_run0Rows.map Grid.ofRows
theorem box29512_12_gram0_run0_eq : (box29512_12_start.bind (run row29512Orientation.signs 10 0xa740ba86a986a153a04342703270734071407310)) = box29512_12_gram0_run0 := by decide +kernel

theorem box29512_12_gram0_run : box29512_12_start.bind (run row29512Orientation.signs 10 0xa740ba86a986a153a04342703270734071407310) = box29512_12_gram0_run0 :=
  box29512_12_gram0_run0_eq

def box29512_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_run0 0 0 4 8 (-117589355706549) false).map Grid.toRows)
def box29512_12_gram0_left : Option (Grid 12) := box29512_12_gram0_leftRows.map Grid.ofRows
theorem box29512_12_gram0_left_eq : splitChild? row29512Orientation.signs box29512_12_gram0_run0 0 0 4 8 (-117589355706549) false = box29512_12_gram0_left := by decide +kernel

def box29512_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_run0 0 0 4 8 (-117589355706549) true).map Grid.toRows)
def box29512_12_gram0_right : Option (Grid 12) := box29512_12_gram0_rightRows.map Grid.ofRows
theorem box29512_12_gram0_right_eq : splitChild? row29512Orientation.signs box29512_12_gram0_run0 0 0 4 8 (-117589355706549) true = box29512_12_gram0_right := by decide +kernel

theorem box29512_12_gram46_run : box29512_12_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram0_right

def box29512_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_right 0 0 0 8 (119621583717204) false).map Grid.toRows)
def box29512_12_gram46_left : Option (Grid 12) := box29512_12_gram46_leftRows.map Grid.ofRows
theorem box29512_12_gram46_left_eq : splitChild? row29512Orientation.signs box29512_12_gram0_right 0 0 0 8 (119621583717204) false = box29512_12_gram46_left := by decide +kernel

def box29512_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_right 0 0 0 8 (119621583717204) true).map Grid.toRows)
def box29512_12_gram46_right : Option (Grid 12) := box29512_12_gram46_rightRows.map Grid.ofRows
theorem box29512_12_gram46_right_eq : splitChild? row29512Orientation.signs box29512_12_gram0_right 0 0 0 8 (119621583717204) true = box29512_12_gram46_right := by decide +kernel

theorem box29512_12_gram54_run : box29512_12_gram46_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram46_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram46_right

def box29512_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram46_right 0 0 4 8 (-72088758595504) false).map Grid.toRows)
def box29512_12_gram54_left : Option (Grid 12) := box29512_12_gram54_leftRows.map Grid.ofRows
theorem box29512_12_gram54_left_eq : splitChild? row29512Orientation.signs box29512_12_gram46_right 0 0 4 8 (-72088758595504) false = box29512_12_gram54_left := by decide +kernel

def box29512_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram46_right 0 0 4 8 (-72088758595504) true).map Grid.toRows)
def box29512_12_gram54_right : Option (Grid 12) := box29512_12_gram54_rightRows.map Grid.ofRows
theorem box29512_12_gram54_right_eq : splitChild? row29512Orientation.signs box29512_12_gram46_right 0 0 4 8 (-72088758595504) true = box29512_12_gram54_right := by decide +kernel

theorem box29512_12_gram55_run : box29512_12_gram54_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram54_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram54_left

def box29512_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram54_left 0 0 0 8 (164106066822922) false).map Grid.toRows)
def box29512_12_gram55_left : Option (Grid 12) := box29512_12_gram55_leftRows.map Grid.ofRows
theorem box29512_12_gram55_left_eq : splitChild? row29512Orientation.signs box29512_12_gram54_left 0 0 0 8 (164106066822922) false = box29512_12_gram55_left := by decide +kernel

def box29512_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram54_left 0 0 0 8 (164106066822922) true).map Grid.toRows)
def box29512_12_gram55_right : Option (Grid 12) := box29512_12_gram55_rightRows.map Grid.ofRows
theorem box29512_12_gram55_right_eq : splitChild? row29512Orientation.signs box29512_12_gram54_left 0 0 0 8 (164106066822922) true = box29512_12_gram55_right := by decide +kernel

def box29512_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram55_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_12_gram65_run0 : Option (Grid 12) := box29512_12_gram65_run0Rows.map Grid.ofRows
theorem box29512_12_gram65_run0_eq : (box29512_12_gram55_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_12_gram65_run0 := by decide +kernel

theorem box29512_12_gram65_run : box29512_12_gram55_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_12_gram65_run0 :=
  box29512_12_gram65_run0_eq

def box29512_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_run0 0 0 4 8 (-94839057151027) false).map Grid.toRows)
def box29512_12_gram65_left : Option (Grid 12) := box29512_12_gram65_leftRows.map Grid.ofRows
theorem box29512_12_gram65_left_eq : splitChild? row29512Orientation.signs box29512_12_gram65_run0 0 0 4 8 (-94839057151027) false = box29512_12_gram65_left := by decide +kernel

def box29512_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_run0 0 0 4 8 (-94839057151027) true).map Grid.toRows)
def box29512_12_gram65_right : Option (Grid 12) := box29512_12_gram65_rightRows.map Grid.ofRows
theorem box29512_12_gram65_right_eq : splitChild? row29512Orientation.signs box29512_12_gram65_run0 0 0 4 8 (-94839057151027) true = box29512_12_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
