module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27689_13_start : Option (Grid 12) := box27689_13_startRows.map Grid.ofRows
theorem box27689_13_start_eq : (some (angleStart row27689Pattern row27689Cuts (208590549928640, 208959985835573))) = box27689_13_start := by decide +kernel

def box27689_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_start.bind (run row27689Orientation.signs 7 0x97b476b2b27676b264b7b27676b2))).map Grid.toRows)
def box27689_13_gram0_run0 : Option (Grid 12) := box27689_13_gram0_run0Rows.map Grid.ofRows
theorem box27689_13_gram0_run0_eq : (box27689_13_start.bind (run row27689Orientation.signs 7 0x97b476b2b27676b264b7b27676b2)) = box27689_13_gram0_run0 := by decide +kernel

theorem box27689_13_gram0_run : box27689_13_start.bind (run row27689Orientation.signs 7 0x97b476b2b27676b264b7b27676b2) = box27689_13_gram0_run0 :=
  box27689_13_gram0_run0_eq

def box27689_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram0_run0 0 0 3 7 (120321873988820) false).map Grid.toRows)
def box27689_13_gram0_left : Option (Grid 12) := box27689_13_gram0_leftRows.map Grid.ofRows
theorem box27689_13_gram0_left_eq : splitChild? row27689Orientation.signs box27689_13_gram0_run0 0 0 3 7 (120321873988820) false = box27689_13_gram0_left := by decide +kernel

def box27689_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram0_run0 0 0 3 7 (120321873988820) true).map Grid.toRows)
def box27689_13_gram0_right : Option (Grid 12) := box27689_13_gram0_rightRows.map Grid.ofRows
theorem box27689_13_gram0_right_eq : splitChild? row27689Orientation.signs box27689_13_gram0_run0 0 0 3 7 (120321873988820) true = box27689_13_gram0_right := by decide +kernel

theorem box27689_13_gram1_run : box27689_13_gram0_left.bind (run row27689Orientation.signs 0 0x0) = box27689_13_gram0_left :=
  run_from_zero row27689Orientation.signs 0 box27689_13_gram0_left

def box27689_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram0_left 0 0 1 7 (-115210183657350) false).map Grid.toRows)
def box27689_13_gram1_left : Option (Grid 12) := box27689_13_gram1_leftRows.map Grid.ofRows
theorem box27689_13_gram1_left_eq : splitChild? row27689Orientation.signs box27689_13_gram0_left 0 0 1 7 (-115210183657350) false = box27689_13_gram1_left := by decide +kernel

def box27689_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram0_left 0 0 1 7 (-115210183657350) true).map Grid.toRows)
def box27689_13_gram1_right : Option (Grid 12) := box27689_13_gram1_rightRows.map Grid.ofRows
theorem box27689_13_gram1_right_eq : splitChild? row27689Orientation.signs box27689_13_gram0_left 0 0 1 7 (-115210183657350) true = box27689_13_gram1_right := by decide +kernel

theorem box27689_13_gram3_run : box27689_13_gram1_right.bind (run row27689Orientation.signs 0 0x0) = box27689_13_gram1_right :=
  run_from_zero row27689Orientation.signs 0 box27689_13_gram1_right

def box27689_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram1_right 0 0 3 7 (76002818065444) false).map Grid.toRows)
def box27689_13_gram3_left : Option (Grid 12) := box27689_13_gram3_leftRows.map Grid.ofRows
theorem box27689_13_gram3_left_eq : splitChild? row27689Orientation.signs box27689_13_gram1_right 0 0 3 7 (76002818065444) false = box27689_13_gram3_left := by decide +kernel

def box27689_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram1_right 0 0 3 7 (76002818065444) true).map Grid.toRows)
def box27689_13_gram3_right : Option (Grid 12) := box27689_13_gram3_rightRows.map Grid.ofRows
theorem box27689_13_gram3_right_eq : splitChild? row27689Orientation.signs box27689_13_gram1_right 0 0 3 7 (76002818065444) true = box27689_13_gram3_right := by decide +kernel

def box27689_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram3_left.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
def box27689_13_gram4_run0 : Option (Grid 12) := box27689_13_gram4_run0Rows.map Grid.ofRows
theorem box27689_13_gram4_run0_eq : (box27689_13_gram3_left.bind (run row27689Orientation.signs 1 0xb387)) = box27689_13_gram4_run0 := by decide +kernel

theorem box27689_13_gram4_run : box27689_13_gram3_left.bind (run row27689Orientation.signs 1 0xb387) = box27689_13_gram4_run0 :=
  box27689_13_gram4_run0_eq

def box27689_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram4_run0 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27689_13_gram4_left : Option (Grid 12) := box27689_13_gram4_leftRows.map Grid.ofRows
theorem box27689_13_gram4_left_eq : splitChild? row27689Orientation.signs box27689_13_gram4_run0 0 0 1 7 (-71446237879839) false = box27689_13_gram4_left := by decide +kernel

def box27689_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram4_run0 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27689_13_gram4_right : Option (Grid 12) := box27689_13_gram4_rightRows.map Grid.ofRows
theorem box27689_13_gram4_right_eq : splitChild? row27689Orientation.signs box27689_13_gram4_run0 0 0 1 7 (-71446237879839) true = box27689_13_gram4_right := by decide +kernel

def box27689_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram4_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
def box27689_13_gram5_run0 : Option (Grid 12) := box27689_13_gram5_run0Rows.map Grid.ofRows
theorem box27689_13_gram5_run0_eq : (box27689_13_gram4_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_13_gram5_run0 := by decide +kernel

theorem box27689_13_gram5_run : box27689_13_gram4_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_13_gram5_run0 :=
  box27689_13_gram5_run0_eq

def box27689_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram5_run0 0 0 3 7 (53843290103756) false).map Grid.toRows)
def box27689_13_gram5_left : Option (Grid 12) := box27689_13_gram5_leftRows.map Grid.ofRows
theorem box27689_13_gram5_left_eq : splitChild? row27689Orientation.signs box27689_13_gram5_run0 0 0 3 7 (53843290103756) false = box27689_13_gram5_left := by decide +kernel

def box27689_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram5_run0 0 0 3 7 (53843290103756) true).map Grid.toRows)
def box27689_13_gram5_right : Option (Grid 12) := box27689_13_gram5_rightRows.map Grid.ofRows
theorem box27689_13_gram5_right_eq : splitChild? row27689Orientation.signs box27689_13_gram5_run0 0 0 3 7 (53843290103756) true = box27689_13_gram5_right := by decide +kernel

def box27689_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram4_right.bind (run row27689Orientation.signs 5 0xb471b173b193a1879174))).map Grid.toRows)
def box27689_13_gram36_run0 : Option (Grid 12) := box27689_13_gram36_run0Rows.map Grid.ofRows
theorem box27689_13_gram36_run0_eq : (box27689_13_gram4_right.bind (run row27689Orientation.signs 5 0xb471b173b193a1879174)) = box27689_13_gram36_run0 := by decide +kernel

theorem box27689_13_gram36_run : box27689_13_gram4_right.bind (run row27689Orientation.signs 5 0xb471b173b193a1879174) = box27689_13_gram36_run0 :=
  box27689_13_gram36_run0_eq

def box27689_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram36_run0 0 0 3 7 (53843290103756) false).map Grid.toRows)
def box27689_13_gram36_left : Option (Grid 12) := box27689_13_gram36_leftRows.map Grid.ofRows
theorem box27689_13_gram36_left_eq : splitChild? row27689Orientation.signs box27689_13_gram36_run0 0 0 3 7 (53843290103756) false = box27689_13_gram36_left := by decide +kernel

def box27689_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram36_run0 0 0 3 7 (53843290103756) true).map Grid.toRows)
def box27689_13_gram36_right : Option (Grid 12) := box27689_13_gram36_rightRows.map Grid.ofRows
theorem box27689_13_gram36_right_eq : splitChild? row27689Orientation.signs box27689_13_gram36_run0 0 0 3 7 (53843290103756) true = box27689_13_gram36_right := by decide +kernel

def box27689_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram36_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
def box27689_13_gram52_run0 : Option (Grid 12) := box27689_13_gram52_run0Rows.map Grid.ofRows
theorem box27689_13_gram52_run0_eq : (box27689_13_gram36_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_13_gram52_run0 := by decide +kernel

theorem box27689_13_gram52_run : box27689_13_gram36_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_13_gram52_run0 :=
  box27689_13_gram52_run0_eq

def box27689_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram52_run0 0 0 1 7 (-49564264991084) false).map Grid.toRows)
def box27689_13_gram52_left : Option (Grid 12) := box27689_13_gram52_leftRows.map Grid.ofRows
theorem box27689_13_gram52_left_eq : splitChild? row27689Orientation.signs box27689_13_gram52_run0 0 0 1 7 (-49564264991084) false = box27689_13_gram52_left := by decide +kernel

def box27689_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram52_run0 0 0 1 7 (-49564264991084) true).map Grid.toRows)
def box27689_13_gram52_right : Option (Grid 12) := box27689_13_gram52_rightRows.map Grid.ofRows
theorem box27689_13_gram52_right_eq : splitChild? row27689Orientation.signs box27689_13_gram52_run0 0 0 1 7 (-49564264991084) true = box27689_13_gram52_right := by decide +kernel

theorem box27689_13_gram75_run : box27689_13_gram3_right.bind (run row27689Orientation.signs 0 0x0) = box27689_13_gram3_right :=
  run_from_zero row27689Orientation.signs 0 box27689_13_gram3_right

def box27689_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram3_right 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27689_13_gram75_left : Option (Grid 12) := box27689_13_gram75_leftRows.map Grid.ofRows
theorem box27689_13_gram75_left_eq : splitChild? row27689Orientation.signs box27689_13_gram3_right 0 0 1 7 (-71446237879839) false = box27689_13_gram75_left := by decide +kernel

def box27689_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram3_right 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27689_13_gram75_right : Option (Grid 12) := box27689_13_gram75_rightRows.map Grid.ofRows
theorem box27689_13_gram75_right_eq : splitChild? row27689Orientation.signs box27689_13_gram3_right 0 0 1 7 (-71446237879839) true = box27689_13_gram75_right := by decide +kernel

theorem box27689_13_gram81_run : box27689_13_gram75_right.bind (run row27689Orientation.signs 0 0x0) = box27689_13_gram75_right :=
  run_from_zero row27689Orientation.signs 0 box27689_13_gram75_right

def box27689_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram75_right 0 0 3 7 (98162346027132) false).map Grid.toRows)
def box27689_13_gram81_left : Option (Grid 12) := box27689_13_gram81_leftRows.map Grid.ofRows
theorem box27689_13_gram81_left_eq : splitChild? row27689Orientation.signs box27689_13_gram75_right 0 0 3 7 (98162346027132) false = box27689_13_gram81_left := by decide +kernel

def box27689_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram75_right 0 0 3 7 (98162346027132) true).map Grid.toRows)
def box27689_13_gram81_right : Option (Grid 12) := box27689_13_gram81_rightRows.map Grid.ofRows
theorem box27689_13_gram81_right_eq : splitChild? row27689Orientation.signs box27689_13_gram75_right 0 0 3 7 (98162346027132) true = box27689_13_gram81_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
