module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10458_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box10458_13_start : Option (Grid 12) := box10458_13_startRows.map Grid.ofRows
theorem box10458_13_start_eq : (some (angleStart row10458Pattern row10458Cuts (209329421742506, 209698857649439))) = box10458_13_start := by decide +kernel

def box10458_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_start.bind (run row10458Orientation.signs 5 0x86bab4a8937263729271))).map Grid.toRows)
def box10458_13_gram0_run0 : Option (Grid 12) := box10458_13_gram0_run0Rows.map Grid.ofRows
theorem box10458_13_gram0_run0_eq : (box10458_13_start.bind (run row10458Orientation.signs 5 0x86bab4a8937263729271)) = box10458_13_gram0_run0 := by decide +kernel

theorem box10458_13_gram0_run : box10458_13_start.bind (run row10458Orientation.signs 5 0x86bab4a8937263729271) = box10458_13_gram0_run0 :=
  box10458_13_gram0_run0_eq

def box10458_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram0_run0 0 0 3 9 (-129539168934938) false).map Grid.toRows)
def box10458_13_gram0_left : Option (Grid 12) := box10458_13_gram0_leftRows.map Grid.ofRows
theorem box10458_13_gram0_left_eq : splitChild? row10458Orientation.signs box10458_13_gram0_run0 0 0 3 9 (-129539168934938) false = box10458_13_gram0_left := by decide +kernel

def box10458_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram0_run0 0 0 3 9 (-129539168934938) true).map Grid.toRows)
def box10458_13_gram0_right : Option (Grid 12) := box10458_13_gram0_rightRows.map Grid.ofRows
theorem box10458_13_gram0_right_eq : splitChild? row10458Orientation.signs box10458_13_gram0_run0 0 0 3 9 (-129539168934938) true = box10458_13_gram0_right := by decide +kernel

def box10458_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram0_right.bind (run row10458Orientation.signs 15 0x403143804310403143804310403143804310403143802130431040314380))).map Grid.toRows)
def box10458_13_gram10_run0 : Option (Grid 12) := box10458_13_gram10_run0Rows.map Grid.ofRows
theorem box10458_13_gram10_run0_eq : (box10458_13_gram0_right.bind (run row10458Orientation.signs 15 0x403143804310403143804310403143804310403143802130431040314380)) = box10458_13_gram10_run0 := by decide +kernel

theorem box10458_13_gram10_run : box10458_13_gram0_right.bind (run row10458Orientation.signs 15 0x403143804310403143804310403143804310403143802130431040314380) = box10458_13_gram10_run0 :=
  box10458_13_gram10_run0_eq

def box10458_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram10_run0 0 0 3 4 (101006907788480) false).map Grid.toRows)
def box10458_13_gram10_left : Option (Grid 12) := box10458_13_gram10_leftRows.map Grid.ofRows
theorem box10458_13_gram10_left_eq : splitChild? row10458Orientation.signs box10458_13_gram10_run0 0 0 3 4 (101006907788480) false = box10458_13_gram10_left := by decide +kernel

def box10458_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram10_run0 0 0 3 4 (101006907788480) true).map Grid.toRows)
def box10458_13_gram10_right : Option (Grid 12) := box10458_13_gram10_rightRows.map Grid.ofRows
theorem box10458_13_gram10_right_eq : splitChild? row10458Orientation.signs box10458_13_gram10_run0 0 0 3 4 (101006907788480) true = box10458_13_gram10_right := by decide +kernel

def box10458_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram10_left.bind (run row10458Orientation.signs 3 0x904143804031))).map Grid.toRows)
def box10458_13_gram11_run0 : Option (Grid 12) := box10458_13_gram11_run0Rows.map Grid.ofRows
theorem box10458_13_gram11_run0_eq : (box10458_13_gram10_left.bind (run row10458Orientation.signs 3 0x904143804031)) = box10458_13_gram11_run0 := by decide +kernel

theorem box10458_13_gram11_run : box10458_13_gram10_left.bind (run row10458Orientation.signs 3 0x904143804031) = box10458_13_gram11_run0 :=
  box10458_13_gram11_run0_eq

def box10458_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram11_run0 0 0 3 9 (-89459324577688) false).map Grid.toRows)
def box10458_13_gram11_left : Option (Grid 12) := box10458_13_gram11_leftRows.map Grid.ofRows
theorem box10458_13_gram11_left_eq : splitChild? row10458Orientation.signs box10458_13_gram11_run0 0 0 3 9 (-89459324577688) false = box10458_13_gram11_left := by decide +kernel

def box10458_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram11_run0 0 0 3 9 (-89459324577688) true).map Grid.toRows)
def box10458_13_gram11_right : Option (Grid 12) := box10458_13_gram11_rightRows.map Grid.ofRows
theorem box10458_13_gram11_right_eq : splitChild? row10458Orientation.signs box10458_13_gram11_run0 0 0 3 9 (-89459324577688) true = box10458_13_gram11_right := by decide +kernel

theorem box10458_13_gram12_run : box10458_13_gram11_left.bind (run row10458Orientation.signs 0 0x0) = box10458_13_gram11_left :=
  run_from_zero row10458Orientation.signs 0 box10458_13_gram11_left

def box10458_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram11_left 0 0 3 4 (77154862751901) false).map Grid.toRows)
def box10458_13_gram12_left : Option (Grid 12) := box10458_13_gram12_leftRows.map Grid.ofRows
theorem box10458_13_gram12_left_eq : splitChild? row10458Orientation.signs box10458_13_gram11_left 0 0 3 4 (77154862751901) false = box10458_13_gram12_left := by decide +kernel

def box10458_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram11_left 0 0 3 4 (77154862751901) true).map Grid.toRows)
def box10458_13_gram12_right : Option (Grid 12) := box10458_13_gram12_rightRows.map Grid.ofRows
theorem box10458_13_gram12_right_eq : splitChild? row10458Orientation.signs box10458_13_gram11_left 0 0 3 4 (77154862751901) true = box10458_13_gram12_right := by decide +kernel

def box10458_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram12_right.bind (run row10458Orientation.signs 6 0x213032708740814370434031))).map Grid.toRows)
def box10458_13_gram18_run0 : Option (Grid 12) := box10458_13_gram18_run0Rows.map Grid.ofRows
theorem box10458_13_gram18_run0_eq : (box10458_13_gram12_right.bind (run row10458Orientation.signs 6 0x213032708740814370434031)) = box10458_13_gram18_run0 := by decide +kernel

theorem box10458_13_gram18_run : box10458_13_gram12_right.bind (run row10458Orientation.signs 6 0x213032708740814370434031) = box10458_13_gram18_run0 :=
  box10458_13_gram18_run0_eq

def box10458_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram18_run0 0 0 3 9 (-109499246756313) false).map Grid.toRows)
def box10458_13_gram18_left : Option (Grid 12) := box10458_13_gram18_leftRows.map Grid.ofRows
theorem box10458_13_gram18_left_eq : splitChild? row10458Orientation.signs box10458_13_gram18_run0 0 0 3 9 (-109499246756313) false = box10458_13_gram18_left := by decide +kernel

def box10458_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram18_run0 0 0 3 9 (-109499246756313) true).map Grid.toRows)
def box10458_13_gram18_right : Option (Grid 12) := box10458_13_gram18_rightRows.map Grid.ofRows
theorem box10458_13_gram18_right_eq : splitChild? row10458Orientation.signs box10458_13_gram18_run0 0 0 3 9 (-109499246756313) true = box10458_13_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
