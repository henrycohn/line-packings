module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box29512_13_start : Option (Grid 12) := box29512_13_startRows.map Grid.ofRows
theorem box29512_13_start_eq : (some (angleStart row29512Pattern row29512Cuts (208590549928640, 208959985835573))) = box29512_13_start := by decide +kernel

def box29512_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_start.bind (run row29512Orientation.signs 10 0xa740a986a253a153a04342703270734071407310))).map Grid.toRows)
def box29512_13_gram0_run0 : Option (Grid 12) := box29512_13_gram0_run0Rows.map Grid.ofRows
theorem box29512_13_gram0_run0_eq : (box29512_13_start.bind (run row29512Orientation.signs 10 0xa740a986a253a153a04342703270734071407310)) = box29512_13_gram0_run0 := by decide +kernel

theorem box29512_13_gram0_run : box29512_13_start.bind (run row29512Orientation.signs 10 0xa740a986a253a153a04342703270734071407310) = box29512_13_gram0_run0 :=
  box29512_13_gram0_run0_eq

def box29512_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_run0 0 0 4 8 (-118321138968951) false).map Grid.toRows)
def box29512_13_gram0_left : Option (Grid 12) := box29512_13_gram0_leftRows.map Grid.ofRows
theorem box29512_13_gram0_left_eq : splitChild? row29512Orientation.signs box29512_13_gram0_run0 0 0 4 8 (-118321138968951) false = box29512_13_gram0_left := by decide +kernel

def box29512_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_run0 0 0 4 8 (-118321138968951) true).map Grid.toRows)
def box29512_13_gram0_right : Option (Grid 12) := box29512_13_gram0_rightRows.map Grid.ofRows
theorem box29512_13_gram0_right_eq : splitChild? row29512Orientation.signs box29512_13_gram0_run0 0 0 4 8 (-118321138968951) true = box29512_13_gram0_right := by decide +kernel

theorem box29512_13_gram48_run : box29512_13_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram0_right

def box29512_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_right 0 0 0 8 (120321873988820) false).map Grid.toRows)
def box29512_13_gram48_left : Option (Grid 12) := box29512_13_gram48_leftRows.map Grid.ofRows
theorem box29512_13_gram48_left_eq : splitChild? row29512Orientation.signs box29512_13_gram0_right 0 0 0 8 (120321873988820) false = box29512_13_gram48_left := by decide +kernel

def box29512_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_right 0 0 0 8 (120321873988820) true).map Grid.toRows)
def box29512_13_gram48_right : Option (Grid 12) := box29512_13_gram48_rightRows.map Grid.ofRows
theorem box29512_13_gram48_right_eq : splitChild? row29512Orientation.signs box29512_13_gram0_right 0 0 0 8 (120321873988820) true = box29512_13_gram48_right := by decide +kernel

theorem box29512_13_gram56_run : box29512_13_gram48_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram48_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram48_right

def box29512_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram48_right 0 0 4 8 (-73001715535640) false).map Grid.toRows)
def box29512_13_gram56_left : Option (Grid 12) := box29512_13_gram56_leftRows.map Grid.ofRows
theorem box29512_13_gram56_left_eq : splitChild? row29512Orientation.signs box29512_13_gram48_right 0 0 4 8 (-73001715535640) false = box29512_13_gram56_left := by decide +kernel

def box29512_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram48_right 0 0 4 8 (-73001715535640) true).map Grid.toRows)
def box29512_13_gram56_right : Option (Grid 12) := box29512_13_gram56_rightRows.map Grid.ofRows
theorem box29512_13_gram56_right_eq : splitChild? row29512Orientation.signs box29512_13_gram48_right 0 0 4 8 (-73001715535640) true = box29512_13_gram56_right := by decide +kernel

theorem box29512_13_gram57_run : box29512_13_gram56_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram56_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram56_left

def box29512_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram56_left 0 0 0 8 (164640929912196) false).map Grid.toRows)
def box29512_13_gram57_left : Option (Grid 12) := box29512_13_gram57_leftRows.map Grid.ofRows
theorem box29512_13_gram57_left_eq : splitChild? row29512Orientation.signs box29512_13_gram56_left 0 0 0 8 (164640929912196) false = box29512_13_gram57_left := by decide +kernel

def box29512_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram56_left 0 0 0 8 (164640929912196) true).map Grid.toRows)
def box29512_13_gram57_right : Option (Grid 12) := box29512_13_gram57_rightRows.map Grid.ofRows
theorem box29512_13_gram57_right_eq : splitChild? row29512Orientation.signs box29512_13_gram56_left 0 0 0 8 (164640929912196) true = box29512_13_gram57_right := by decide +kernel

def box29512_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram57_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_13_gram67_run0 : Option (Grid 12) := box29512_13_gram67_run0Rows.map Grid.ofRows
theorem box29512_13_gram67_run0_eq : (box29512_13_gram57_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_13_gram67_run0 := by decide +kernel

theorem box29512_13_gram67_run : box29512_13_gram57_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_13_gram67_run0 :=
  box29512_13_gram67_run0_eq

def box29512_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_run0 0 0 4 8 (-95661427252296) false).map Grid.toRows)
def box29512_13_gram67_left : Option (Grid 12) := box29512_13_gram67_leftRows.map Grid.ofRows
theorem box29512_13_gram67_left_eq : splitChild? row29512Orientation.signs box29512_13_gram67_run0 0 0 4 8 (-95661427252296) false = box29512_13_gram67_left := by decide +kernel

def box29512_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_run0 0 0 4 8 (-95661427252296) true).map Grid.toRows)
def box29512_13_gram67_right : Option (Grid 12) := box29512_13_gram67_rightRows.map Grid.ofRows
theorem box29512_13_gram67_right_eq : splitChild? row29512Orientation.signs box29512_13_gram67_run0 0 0 4 8 (-95661427252296) true = box29512_13_gram67_right := by decide +kernel

theorem box29512_13_gram123_run : box29512_13_gram67_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram67_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram67_right

def box29512_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_right 0 0 0 8 (186800457873884) false).map Grid.toRows)
def box29512_13_gram123_left : Option (Grid 12) := box29512_13_gram123_leftRows.map Grid.ofRows
theorem box29512_13_gram123_left_eq : splitChild? row29512Orientation.signs box29512_13_gram67_right 0 0 0 8 (186800457873884) false = box29512_13_gram123_left := by decide +kernel

def box29512_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_right 0 0 0 8 (186800457873884) true).map Grid.toRows)
def box29512_13_gram123_right : Option (Grid 12) := box29512_13_gram123_rightRows.map Grid.ofRows
theorem box29512_13_gram123_right_eq : splitChild? row29512Orientation.signs box29512_13_gram67_right 0 0 0 8 (186800457873884) true = box29512_13_gram123_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
