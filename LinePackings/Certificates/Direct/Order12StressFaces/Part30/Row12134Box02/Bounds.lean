module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box12134_2_start : Option (Grid 12) := box12134_2_startRows.map Grid.ofRows
theorem box12134_2_start_eq : (some (angleStart row12134Pattern row12134Cuts (204526754952379, 204896190859312))) = box12134_2_start := by decide +kernel

def box12134_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_start.bind (run row12134Orientation.signs 2 0x95b8b765))).map Grid.toRows)
def box12134_2_gram0_run0 : Option (Grid 12) := box12134_2_gram0_run0Rows.map Grid.ofRows
theorem box12134_2_gram0_run0_eq : (box12134_2_start.bind (run row12134Orientation.signs 2 0x95b8b765)) = box12134_2_gram0_run0 := by decide +kernel

theorem box12134_2_gram0_run : box12134_2_start.bind (run row12134Orientation.signs 2 0x95b8b765) = box12134_2_gram0_run0 :=
  box12134_2_gram0_run0_eq

def box12134_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram0_run0 0 0 3 9 (110324860391599) false).map Grid.toRows)
def box12134_2_gram0_left : Option (Grid 12) := box12134_2_gram0_leftRows.map Grid.ofRows
theorem box12134_2_gram0_left_eq : splitChild? row12134Orientation.signs box12134_2_gram0_run0 0 0 3 9 (110324860391599) false = box12134_2_gram0_left := by decide +kernel

def box12134_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram0_run0 0 0 3 9 (110324860391599) true).map Grid.toRows)
def box12134_2_gram0_right : Option (Grid 12) := box12134_2_gram0_rightRows.map Grid.ofRows
theorem box12134_2_gram0_right_eq : splitChild? row12134Orientation.signs box12134_2_gram0_run0 0 0 3 9 (110324860391599) true = box12134_2_gram0_right := by decide +kernel

def box12134_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram0_left.bind (run row12134Orientation.signs 2 0xb3985398))).map Grid.toRows)
def box12134_2_gram1_run0 : Option (Grid 12) := box12134_2_gram1_run0Rows.map Grid.ofRows
theorem box12134_2_gram1_run0_eq : (box12134_2_gram0_left.bind (run row12134Orientation.signs 2 0xb3985398)) = box12134_2_gram1_run0 := by decide +kernel

theorem box12134_2_gram1_run : box12134_2_gram0_left.bind (run row12134Orientation.signs 2 0xb3985398) = box12134_2_gram1_run0 :=
  box12134_2_gram1_run0_eq

def box12134_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram1_run0 0 0 3 10 (-110324860391599) false).map Grid.toRows)
def box12134_2_gram1_left : Option (Grid 12) := box12134_2_gram1_leftRows.map Grid.ofRows
theorem box12134_2_gram1_left_eq : splitChild? row12134Orientation.signs box12134_2_gram1_run0 0 0 3 10 (-110324860391599) false = box12134_2_gram1_left := by decide +kernel

def box12134_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram1_run0 0 0 3 10 (-110324860391599) true).map Grid.toRows)
def box12134_2_gram1_right : Option (Grid 12) := box12134_2_gram1_rightRows.map Grid.ofRows
theorem box12134_2_gram1_right_eq : splitChild? row12134Orientation.signs box12134_2_gram1_run0 0 0 3 10 (-110324860391599) true = box12134_2_gram1_right := by decide +kernel

theorem box12134_2_gram88_run : box12134_2_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram0_right

def box12134_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram0_right 0 0 3 10 (-110324860391599) false).map Grid.toRows)
def box12134_2_gram88_left : Option (Grid 12) := box12134_2_gram88_leftRows.map Grid.ofRows
theorem box12134_2_gram88_left_eq : splitChild? row12134Orientation.signs box12134_2_gram0_right 0 0 3 10 (-110324860391599) false = box12134_2_gram88_left := by decide +kernel

def box12134_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram0_right 0 0 3 10 (-110324860391599) true).map Grid.toRows)
def box12134_2_gram88_right : Option (Grid 12) := box12134_2_gram88_rightRows.map Grid.ofRows
theorem box12134_2_gram88_right_eq : splitChild? row12134Orientation.signs box12134_2_gram0_right 0 0 3 10 (-110324860391599) true = box12134_2_gram88_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
