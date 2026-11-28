module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27031_2_start : Option (Grid 12) := box27031_2_startRows.map Grid.ofRows
theorem box27031_2_start_eq : (some (angleStart row27031Pattern row27031Cuts (204526754952379, 204896190859312))) = box27031_2_start := by decide +kernel

def box27031_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_start.bind (run row27031Orientation.signs 8 0x21304210321021303210213032102130))).map Grid.toRows)
def box27031_2_gram0_run0 : Option (Grid 12) := box27031_2_gram0_run0Rows.map Grid.ofRows
theorem box27031_2_gram0_run0_eq : (box27031_2_start.bind (run row27031Orientation.signs 8 0x21304210321021303210213032102130)) = box27031_2_gram0_run0 := by decide +kernel

theorem box27031_2_gram0_run : box27031_2_start.bind (run row27031Orientation.signs 8 0x21304210321021303210213032102130) = box27031_2_gram0_run0 :=
  box27031_2_gram0_run0_eq

def box27031_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_run0 0 0 0 10 (-14120403086349) false).map Grid.toRows)
def box27031_2_gram0_left : Option (Grid 12) := box27031_2_gram0_leftRows.map Grid.ofRows
theorem box27031_2_gram0_left_eq : splitChild? row27031Orientation.signs box27031_2_gram0_run0 0 0 0 10 (-14120403086349) false = box27031_2_gram0_left := by decide +kernel

def box27031_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_run0 0 0 0 10 (-14120403086349) true).map Grid.toRows)
def box27031_2_gram0_right : Option (Grid 12) := box27031_2_gram0_rightRows.map Grid.ofRows
theorem box27031_2_gram0_right_eq : splitChild? row27031Orientation.signs box27031_2_gram0_run0 0 0 0 10 (-14120403086349) true = box27031_2_gram0_right := by decide +kernel

theorem box27031_2_gram1_run : box27031_2_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram0_left

def box27031_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_left 0 0 0 10 (-109508296972831) false).map Grid.toRows)
def box27031_2_gram1_left : Option (Grid 12) := box27031_2_gram1_leftRows.map Grid.ofRows
theorem box27031_2_gram1_left_eq : splitChild? row27031Orientation.signs box27031_2_gram0_left 0 0 0 10 (-109508296972831) false = box27031_2_gram1_left := by decide +kernel

def box27031_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_left 0 0 0 10 (-109508296972831) true).map Grid.toRows)
def box27031_2_gram1_right : Option (Grid 12) := box27031_2_gram1_rightRows.map Grid.ofRows
theorem box27031_2_gram1_right_eq : splitChild? row27031Orientation.signs box27031_2_gram0_left 0 0 0 10 (-109508296972831) true = box27031_2_gram1_right := by decide +kernel

theorem box27031_2_gram2_run : box27031_2_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram1_left

def box27031_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram1_left 0 0 0 7 (110324860391599) false).map Grid.toRows)
def box27031_2_gram2_left : Option (Grid 12) := box27031_2_gram2_leftRows.map Grid.ofRows
theorem box27031_2_gram2_left_eq : splitChild? row27031Orientation.signs box27031_2_gram1_left 0 0 0 7 (110324860391599) false = box27031_2_gram2_left := by decide +kernel

def box27031_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram1_left 0 0 0 7 (110324860391599) true).map Grid.toRows)
def box27031_2_gram2_right : Option (Grid 12) := box27031_2_gram2_rightRows.map Grid.ofRows
theorem box27031_2_gram2_right_eq : splitChild? row27031Orientation.signs box27031_2_gram1_left 0 0 0 7 (110324860391599) true = box27031_2_gram2_right := by decide +kernel

theorem box27031_2_gram133_run : box27031_2_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram1_right

def box27031_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram1_right 0 0 0 7 (110324860391599) false).map Grid.toRows)
def box27031_2_gram133_left : Option (Grid 12) := box27031_2_gram133_leftRows.map Grid.ofRows
theorem box27031_2_gram133_left_eq : splitChild? row27031Orientation.signs box27031_2_gram1_right 0 0 0 7 (110324860391599) false = box27031_2_gram133_left := by decide +kernel

def box27031_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram1_right 0 0 0 7 (110324860391599) true).map Grid.toRows)
def box27031_2_gram133_right : Option (Grid 12) := box27031_2_gram133_rightRows.map Grid.ofRows
theorem box27031_2_gram133_right_eq : splitChild? row27031Orientation.signs box27031_2_gram1_right 0 0 0 7 (110324860391599) true = box27031_2_gram133_right := by decide +kernel

def box27031_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram133_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_2_gram221_run0 : Option (Grid 12) := box27031_2_gram221_run0Rows.map Grid.ofRows
theorem box27031_2_gram221_run0_eq : (box27031_2_gram133_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram221_run0 := by decide +kernel

theorem box27031_2_gram221_run : box27031_2_gram133_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram221_run0 :=
  box27031_2_gram221_run0_eq

def box27031_2_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram221_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
def box27031_2_gram221_left : Option (Grid 12) := box27031_2_gram221_leftRows.map Grid.ofRows
theorem box27031_2_gram221_left_eq : splitChild? row27031Orientation.signs box27031_2_gram221_run0 0 0 4 7 (-110324860391599) false = box27031_2_gram221_left := by decide +kernel

def box27031_2_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram221_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
def box27031_2_gram221_right : Option (Grid 12) := box27031_2_gram221_rightRows.map Grid.ofRows
theorem box27031_2_gram221_right_eq : splitChild? row27031Orientation.signs box27031_2_gram221_run0 0 0 4 7 (-110324860391599) true = box27031_2_gram221_right := by decide +kernel

theorem box27031_2_gram344_run : box27031_2_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram0_right

def box27031_2_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_right 0 0 0 10 (81267490800132) false).map Grid.toRows)
def box27031_2_gram344_left : Option (Grid 12) := box27031_2_gram344_leftRows.map Grid.ofRows
theorem box27031_2_gram344_left_eq : splitChild? row27031Orientation.signs box27031_2_gram0_right 0 0 0 10 (81267490800132) false = box27031_2_gram344_left := by decide +kernel

def box27031_2_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram0_right 0 0 0 10 (81267490800132) true).map Grid.toRows)
def box27031_2_gram344_right : Option (Grid 12) := box27031_2_gram344_rightRows.map Grid.ofRows
theorem box27031_2_gram344_right_eq : splitChild? row27031Orientation.signs box27031_2_gram0_right 0 0 0 10 (81267490800132) true = box27031_2_gram344_right := by decide +kernel

theorem box27031_2_gram345_run : box27031_2_gram344_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram344_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram344_left

def box27031_2_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram344_left 0 0 4 7 (-110324860391599) false).map Grid.toRows)
def box27031_2_gram345_left : Option (Grid 12) := box27031_2_gram345_leftRows.map Grid.ofRows
theorem box27031_2_gram345_left_eq : splitChild? row27031Orientation.signs box27031_2_gram344_left 0 0 4 7 (-110324860391599) false = box27031_2_gram345_left := by decide +kernel

def box27031_2_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram344_left 0 0 4 7 (-110324860391599) true).map Grid.toRows)
def box27031_2_gram345_right : Option (Grid 12) := box27031_2_gram345_rightRows.map Grid.ofRows
theorem box27031_2_gram345_right_eq : splitChild? row27031Orientation.signs box27031_2_gram344_left 0 0 4 7 (-110324860391599) true = box27031_2_gram345_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
