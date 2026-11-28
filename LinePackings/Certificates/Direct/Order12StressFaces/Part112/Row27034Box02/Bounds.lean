module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27034_2_start : Option (Grid 12) := box27034_2_startRows.map Grid.ofRows
theorem box27034_2_start_eq : (some (angleStart row27034Pattern row27034Cuts (204526754952379, 204896190859312))) = box27034_2_start := by decide +kernel

def box27034_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_start.bind (run row27034Orientation.signs 9 0x321042302130321021303210213032102130))).map Grid.toRows)
def box27034_2_gram0_run0 : Option (Grid 12) := box27034_2_gram0_run0Rows.map Grid.ofRows
theorem box27034_2_gram0_run0_eq : (box27034_2_start.bind (run row27034Orientation.signs 9 0x321042302130321021303210213032102130)) = box27034_2_gram0_run0 := by decide +kernel

theorem box27034_2_gram0_run : box27034_2_start.bind (run row27034Orientation.signs 9 0x321042302130321021303210213032102130) = box27034_2_gram0_run0 :=
  box27034_2_gram0_run0_eq

def box27034_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_run0 0 0 0 11 (14120403086349) false).map Grid.toRows)
def box27034_2_gram0_left : Option (Grid 12) := box27034_2_gram0_leftRows.map Grid.ofRows
theorem box27034_2_gram0_left_eq : splitChild? row27034Orientation.signs box27034_2_gram0_run0 0 0 0 11 (14120403086349) false = box27034_2_gram0_left := by decide +kernel

def box27034_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_run0 0 0 0 11 (14120403086349) true).map Grid.toRows)
def box27034_2_gram0_right : Option (Grid 12) := box27034_2_gram0_rightRows.map Grid.ofRows
theorem box27034_2_gram0_right_eq : splitChild? row27034Orientation.signs box27034_2_gram0_run0 0 0 0 11 (14120403086349) true = box27034_2_gram0_right := by decide +kernel

theorem box27034_2_gram1_run : box27034_2_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram0_left

def box27034_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_left 0 0 0 11 (-81267490800133) false).map Grid.toRows)
def box27034_2_gram1_left : Option (Grid 12) := box27034_2_gram1_leftRows.map Grid.ofRows
theorem box27034_2_gram1_left_eq : splitChild? row27034Orientation.signs box27034_2_gram0_left 0 0 0 11 (-81267490800133) false = box27034_2_gram1_left := by decide +kernel

def box27034_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_left 0 0 0 11 (-81267490800133) true).map Grid.toRows)
def box27034_2_gram1_right : Option (Grid 12) := box27034_2_gram1_rightRows.map Grid.ofRows
theorem box27034_2_gram1_right_eq : splitChild? row27034Orientation.signs box27034_2_gram0_left 0 0 0 11 (-81267490800133) true = box27034_2_gram1_right := by decide +kernel

theorem box27034_2_gram96_run : box27034_2_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram0_right

def box27034_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_right 0 0 0 11 (109508296972830) false).map Grid.toRows)
def box27034_2_gram96_left : Option (Grid 12) := box27034_2_gram96_leftRows.map Grid.ofRows
theorem box27034_2_gram96_left_eq : splitChild? row27034Orientation.signs box27034_2_gram0_right 0 0 0 11 (109508296972830) false = box27034_2_gram96_left := by decide +kernel

def box27034_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram0_right 0 0 0 11 (109508296972830) true).map Grid.toRows)
def box27034_2_gram96_right : Option (Grid 12) := box27034_2_gram96_rightRows.map Grid.ofRows
theorem box27034_2_gram96_right_eq : splitChild? row27034Orientation.signs box27034_2_gram0_right 0 0 0 11 (109508296972830) true = box27034_2_gram96_right := by decide +kernel

theorem box27034_2_gram97_run : box27034_2_gram96_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram96_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram96_left

def box27034_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram96_left 0 0 0 6 (110324860391599) false).map Grid.toRows)
def box27034_2_gram97_left : Option (Grid 12) := box27034_2_gram97_leftRows.map Grid.ofRows
theorem box27034_2_gram97_left_eq : splitChild? row27034Orientation.signs box27034_2_gram96_left 0 0 0 6 (110324860391599) false = box27034_2_gram97_left := by decide +kernel

def box27034_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram96_left 0 0 0 6 (110324860391599) true).map Grid.toRows)
def box27034_2_gram97_right : Option (Grid 12) := box27034_2_gram97_rightRows.map Grid.ofRows
theorem box27034_2_gram97_right_eq : splitChild? row27034Orientation.signs box27034_2_gram96_left 0 0 0 6 (110324860391599) true = box27034_2_gram97_right := by decide +kernel

def box27034_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram97_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_2_gram185_run0 : Option (Grid 12) := box27034_2_gram185_run0Rows.map Grid.ofRows
theorem box27034_2_gram185_run0_eq : (box27034_2_gram97_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram185_run0 := by decide +kernel

theorem box27034_2_gram185_run : box27034_2_gram97_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram185_run0 :=
  box27034_2_gram185_run0_eq

def box27034_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram185_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
def box27034_2_gram185_left : Option (Grid 12) := box27034_2_gram185_leftRows.map Grid.ofRows
theorem box27034_2_gram185_left_eq : splitChild? row27034Orientation.signs box27034_2_gram185_run0 0 0 4 6 (-110324860391599) false = box27034_2_gram185_left := by decide +kernel

def box27034_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram185_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
def box27034_2_gram185_right : Option (Grid 12) := box27034_2_gram185_rightRows.map Grid.ofRows
theorem box27034_2_gram185_right_eq : splitChild? row27034Orientation.signs box27034_2_gram185_run0 0 0 4 6 (-110324860391599) true = box27034_2_gram185_right := by decide +kernel

theorem box27034_2_gram310_run : box27034_2_gram96_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram96_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram96_right

def box27034_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram96_right 0 0 0 6 (110324860391599) false).map Grid.toRows)
def box27034_2_gram310_left : Option (Grid 12) := box27034_2_gram310_leftRows.map Grid.ofRows
theorem box27034_2_gram310_left_eq : splitChild? row27034Orientation.signs box27034_2_gram96_right 0 0 0 6 (110324860391599) false = box27034_2_gram310_left := by decide +kernel

def box27034_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram96_right 0 0 0 6 (110324860391599) true).map Grid.toRows)
def box27034_2_gram310_right : Option (Grid 12) := box27034_2_gram310_rightRows.map Grid.ofRows
theorem box27034_2_gram310_right_eq : splitChild? row27034Orientation.signs box27034_2_gram96_right 0 0 0 6 (110324860391599) true = box27034_2_gram310_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
