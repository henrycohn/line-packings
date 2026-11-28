module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27136_14_start : Option (Grid 12) := box27136_14_startRows.map Grid.ofRows
theorem box27136_14_start_eq : (some (angleStart row27136Pattern row27136Cuts (208959985835573, 209329421742506))) = box27136_14_start := by decide +kernel

def box27136_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_start.bind (run row27136Orientation.signs 12 0x2130321092767692649742979276719454a3a04390412130))).map Grid.toRows)
def box27136_14_gram0_run0 : Option (Grid 12) := box27136_14_gram0_run0Rows.map Grid.ofRows
theorem box27136_14_gram0_run0_eq : (box27136_14_start.bind (run row27136Orientation.signs 12 0x2130321092767692649742979276719454a3a04390412130)) = box27136_14_gram0_run0 := by decide +kernel

theorem box27136_14_gram0_run : box27136_14_start.bind (run row27136Orientation.signs 12 0x2130321092767692649742979276719454a3a04390412130) = box27136_14_gram0_run0 :=
  box27136_14_gram0_run0_eq

def box27136_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_run0 0 0 3 7 (121023470286590) false).map Grid.toRows)
def box27136_14_gram0_left : Option (Grid 12) := box27136_14_gram0_leftRows.map Grid.ofRows
theorem box27136_14_gram0_left_eq : splitChild? row27136Orientation.signs box27136_14_gram0_run0 0 0 3 7 (121023470286590) false = box27136_14_gram0_left := by decide +kernel

def box27136_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_run0 0 0 3 7 (121023470286590) true).map Grid.toRows)
def box27136_14_gram0_right : Option (Grid 12) := box27136_14_gram0_rightRows.map Grid.ofRows
theorem box27136_14_gram0_right_eq : splitChild? row27136Orientation.signs box27136_14_gram0_run0 0 0 3 7 (121023470286590) true = box27136_14_gram0_right := by decide +kernel

theorem box27136_14_gram1_run : box27136_14_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram0_left

def box27136_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_left 0 0 4 7 (-114758705262649) false).map Grid.toRows)
def box27136_14_gram1_left : Option (Grid 12) := box27136_14_gram1_leftRows.map Grid.ofRows
theorem box27136_14_gram1_left_eq : splitChild? row27136Orientation.signs box27136_14_gram0_left 0 0 4 7 (-114758705262649) false = box27136_14_gram1_left := by decide +kernel

def box27136_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_left 0 0 4 7 (-114758705262649) true).map Grid.toRows)
def box27136_14_gram1_right : Option (Grid 12) := box27136_14_gram1_rightRows.map Grid.ofRows
theorem box27136_14_gram1_right_eq : splitChild? row27136Orientation.signs box27136_14_gram0_left 0 0 4 7 (-114758705262649) true = box27136_14_gram1_right := by decide +kernel

theorem box27136_14_gram3_run : box27136_14_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram1_right

def box27136_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram1_right 0 0 3 7 (76870494558632) false).map Grid.toRows)
def box27136_14_gram3_left : Option (Grid 12) := box27136_14_gram3_leftRows.map Grid.ofRows
theorem box27136_14_gram3_left_eq : splitChild? row27136Orientation.signs box27136_14_gram1_right 0 0 3 7 (76870494558632) false = box27136_14_gram3_left := by decide +kernel

def box27136_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram1_right 0 0 3 7 (76870494558632) true).map Grid.toRows)
def box27136_14_gram3_right : Option (Grid 12) := box27136_14_gram3_rightRows.map Grid.ofRows
theorem box27136_14_gram3_right_eq : splitChild? row27136Orientation.signs box27136_14_gram1_right 0 0 3 7 (76870494558632) true = box27136_14_gram3_right := by decide +kernel

theorem box27136_14_gram7_run : box27136_14_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram3_right

def box27136_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram3_right 0 0 4 7 (-71768533760680) false).map Grid.toRows)
def box27136_14_gram7_left : Option (Grid 12) := box27136_14_gram7_leftRows.map Grid.ofRows
theorem box27136_14_gram7_left_eq : splitChild? row27136Orientation.signs box27136_14_gram3_right 0 0 4 7 (-71768533760680) false = box27136_14_gram7_left := by decide +kernel

def box27136_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram3_right 0 0 4 7 (-71768533760680) true).map Grid.toRows)
def box27136_14_gram7_right : Option (Grid 12) := box27136_14_gram7_rightRows.map Grid.ofRows
theorem box27136_14_gram7_right_eq : splitChild? row27136Orientation.signs box27136_14_gram3_right 0 0 4 7 (-71768533760680) true = box27136_14_gram7_right := by decide +kernel

theorem box27136_14_gram40_run : box27136_14_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram0_right

def box27136_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_right 0 0 4 7 (-82441124086672) false).map Grid.toRows)
def box27136_14_gram40_left : Option (Grid 12) := box27136_14_gram40_leftRows.map Grid.ofRows
theorem box27136_14_gram40_left_eq : splitChild? row27136Orientation.signs box27136_14_gram0_right 0 0 4 7 (-82441124086672) false = box27136_14_gram40_left := by decide +kernel

def box27136_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram0_right 0 0 4 7 (-82441124086672) true).map Grid.toRows)
def box27136_14_gram40_right : Option (Grid 12) := box27136_14_gram40_rightRows.map Grid.ofRows
theorem box27136_14_gram40_right_eq : splitChild? row27136Orientation.signs box27136_14_gram0_right 0 0 4 7 (-82441124086672) true = box27136_14_gram40_right := by decide +kernel

theorem box27136_14_gram42_run : box27136_14_gram40_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram40_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram40_right

def box27136_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram40_right 0 0 3 7 (165176446014548) false).map Grid.toRows)
def box27136_14_gram42_left : Option (Grid 12) := box27136_14_gram42_leftRows.map Grid.ofRows
theorem box27136_14_gram42_left_eq : splitChild? row27136Orientation.signs box27136_14_gram40_right 0 0 3 7 (165176446014548) false = box27136_14_gram42_left := by decide +kernel

def box27136_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram40_right 0 0 3 7 (165176446014548) true).map Grid.toRows)
def box27136_14_gram42_right : Option (Grid 12) := box27136_14_gram42_rightRows.map Grid.ofRows
theorem box27136_14_gram42_right_eq : splitChild? row27136Orientation.signs box27136_14_gram40_right 0 0 3 7 (165176446014548) true = box27136_14_gram42_right := by decide +kernel

theorem box27136_14_gram43_run : box27136_14_gram42_left.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram42_left :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram42_left

def box27136_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram42_left 0 0 4 7 (-55609743172691) false).map Grid.toRows)
def box27136_14_gram43_left : Option (Grid 12) := box27136_14_gram43_leftRows.map Grid.ofRows
theorem box27136_14_gram43_left_eq : splitChild? row27136Orientation.signs box27136_14_gram42_left 0 0 4 7 (-55609743172691) false = box27136_14_gram43_left := by decide +kernel

def box27136_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram42_left 0 0 4 7 (-55609743172691) true).map Grid.toRows)
def box27136_14_gram43_right : Option (Grid 12) := box27136_14_gram43_rightRows.map Grid.ofRows
theorem box27136_14_gram43_right_eq : splitChild? row27136Orientation.signs box27136_14_gram42_left 0 0 4 7 (-55609743172691) true = box27136_14_gram43_right := by decide +kernel

theorem box27136_14_gram79_run : box27136_14_gram43_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram43_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram43_right

def box27136_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram43_right 0 0 3 7 (143099958150569) false).map Grid.toRows)
def box27136_14_gram79_left : Option (Grid 12) := box27136_14_gram79_leftRows.map Grid.ofRows
theorem box27136_14_gram79_left_eq : splitChild? row27136Orientation.signs box27136_14_gram43_right 0 0 3 7 (143099958150569) false = box27136_14_gram79_left := by decide +kernel

def box27136_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram43_right 0 0 3 7 (143099958150569) true).map Grid.toRows)
def box27136_14_gram79_right : Option (Grid 12) := box27136_14_gram79_rightRows.map Grid.ofRows
theorem box27136_14_gram79_right_eq : splitChild? row27136Orientation.signs box27136_14_gram43_right 0 0 3 7 (143099958150569) true = box27136_14_gram79_right := by decide +kernel

def box27136_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram79_left.bind (run row27136Orientation.signs 2 0x80438473))).map Grid.toRows)
def box27136_14_gram80_run0 : Option (Grid 12) := box27136_14_gram80_run0Rows.map Grid.ofRows
theorem box27136_14_gram80_run0_eq : (box27136_14_gram79_left.bind (run row27136Orientation.signs 2 0x80438473)) = box27136_14_gram80_run0 := by decide +kernel

theorem box27136_14_gram80_run : box27136_14_gram79_left.bind (run row27136Orientation.signs 2 0x80438473) = box27136_14_gram80_run0 :=
  box27136_14_gram80_run0_eq

def box27136_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram80_run0 0 0 4 7 (-42194052715701) false).map Grid.toRows)
def box27136_14_gram80_left : Option (Grid 12) := box27136_14_gram80_leftRows.map Grid.ofRows
theorem box27136_14_gram80_left_eq : splitChild? row27136Orientation.signs box27136_14_gram80_run0 0 0 4 7 (-42194052715701) false = box27136_14_gram80_left := by decide +kernel

def box27136_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram80_run0 0 0 4 7 (-42194052715701) true).map Grid.toRows)
def box27136_14_gram80_right : Option (Grid 12) := box27136_14_gram80_rightRows.map Grid.ofRows
theorem box27136_14_gram80_right_eq : splitChild? row27136Orientation.signs box27136_14_gram80_run0 0 0 4 7 (-42194052715701) true = box27136_14_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
