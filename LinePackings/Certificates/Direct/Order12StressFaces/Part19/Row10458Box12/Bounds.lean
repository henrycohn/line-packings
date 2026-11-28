module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10458_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box10458_12_start : Option (Grid 12) := box10458_12_startRows.map Grid.ofRows
theorem box10458_12_start_eq : (some (angleStart row10458Pattern row10458Cuts (208959985835573, 209329421742506))) = box10458_12_start := by decide +kernel

def box10458_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_start.bind (run row10458Orientation.signs 6 0x86bab4a842979276a7926372))).map Grid.toRows)
def box10458_12_gram0_run0 : Option (Grid 12) := box10458_12_gram0_run0Rows.map Grid.ofRows
theorem box10458_12_gram0_run0_eq : (box10458_12_start.bind (run row10458Orientation.signs 6 0x86bab4a842979276a7926372)) = box10458_12_gram0_run0 := by decide +kernel

theorem box10458_12_gram0_run : box10458_12_start.bind (run row10458Orientation.signs 6 0x86bab4a842979276a7926372) = box10458_12_gram0_run0 :=
  box10458_12_gram0_run0_eq

def box10458_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram0_run0 0 0 3 9 (-128080806247741) false).map Grid.toRows)
def box10458_12_gram0_left : Option (Grid 12) := box10458_12_gram0_leftRows.map Grid.ofRows
theorem box10458_12_gram0_left_eq : splitChild? row10458Orientation.signs box10458_12_gram0_run0 0 0 3 9 (-128080806247741) false = box10458_12_gram0_left := by decide +kernel

def box10458_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram0_run0 0 0 3 9 (-128080806247741) true).map Grid.toRows)
def box10458_12_gram0_right : Option (Grid 12) := box10458_12_gram0_rightRows.map Grid.ofRows
theorem box10458_12_gram0_right_eq : splitChild? row10458Orientation.signs box10458_12_gram0_run0 0 0 3 9 (-128080806247741) true = box10458_12_gram0_right := by decide +kernel

def box10458_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram0_right.bind (run row10458Orientation.signs 23 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
def box10458_12_gram10_run0 : Option (Grid 12) := box10458_12_gram10_run0Rows.map Grid.ofRows
theorem box10458_12_gram10_run0_eq : (box10458_12_gram0_right.bind (run row10458Orientation.signs 23 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10458_12_gram10_run0 := by decide +kernel

theorem box10458_12_gram10_run : box10458_12_gram0_right.bind (run row10458Orientation.signs 23 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10458_12_gram10_run0 :=
  box10458_12_gram10_run0_eq

def box10458_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram10_run0 0 0 3 4 (100065295037780) false).map Grid.toRows)
def box10458_12_gram10_left : Option (Grid 12) := box10458_12_gram10_leftRows.map Grid.ofRows
theorem box10458_12_gram10_left_eq : splitChild? row10458Orientation.signs box10458_12_gram10_run0 0 0 3 4 (100065295037780) false = box10458_12_gram10_left := by decide +kernel

def box10458_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram10_run0 0 0 3 4 (100065295037780) true).map Grid.toRows)
def box10458_12_gram10_right : Option (Grid 12) := box10458_12_gram10_rightRows.map Grid.ofRows
theorem box10458_12_gram10_right_eq : splitChild? row10458Orientation.signs box10458_12_gram10_run0 0 0 3 4 (100065295037780) true = box10458_12_gram10_right := by decide +kernel

def box10458_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram10_left.bind (run row10458Orientation.signs 5 0x9041403143804031a384))).map Grid.toRows)
def box10458_12_gram11_run0 : Option (Grid 12) := box10458_12_gram11_run0Rows.map Grid.ofRows
theorem box10458_12_gram11_run0_eq : (box10458_12_gram10_left.bind (run row10458Orientation.signs 5 0x9041403143804031a384)) = box10458_12_gram11_run0 := by decide +kernel

theorem box10458_12_gram11_run : box10458_12_gram10_left.bind (run row10458Orientation.signs 5 0x9041403143804031a384) = box10458_12_gram11_run0 :=
  box10458_12_gram11_run0_eq

def box10458_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram11_run0 0 0 3 9 (-87456498500359) false).map Grid.toRows)
def box10458_12_gram11_left : Option (Grid 12) := box10458_12_gram11_leftRows.map Grid.ofRows
theorem box10458_12_gram11_left_eq : splitChild? row10458Orientation.signs box10458_12_gram11_run0 0 0 3 9 (-87456498500359) false = box10458_12_gram11_left := by decide +kernel

def box10458_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram11_run0 0 0 3 9 (-87456498500359) true).map Grid.toRows)
def box10458_12_gram11_right : Option (Grid 12) := box10458_12_gram11_rightRows.map Grid.ofRows
theorem box10458_12_gram11_right_eq : splitChild? row10458Orientation.signs box10458_12_gram11_run0 0 0 3 9 (-87456498500359) true = box10458_12_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
