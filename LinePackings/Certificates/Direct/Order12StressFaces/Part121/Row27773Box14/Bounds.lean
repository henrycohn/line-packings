module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27773_14_start : Option (Grid 12) := box27773_14_startRows.map Grid.ofRows
theorem box27773_14_start_eq : (some (angleStart row27773Pattern row27773Cuts (208959985835573, 209329421742506))) = box27773_14_start := by decide +kernel

def box27773_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649264a781))).map Grid.toRows)
def box27773_14_gram0_run0 : Option (Grid 12) := box27773_14_gram0_run0Rows.map Grid.ofRows
theorem box27773_14_gram0_run0_eq : (box27773_14_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649264a781)) = box27773_14_gram0_run0 := by decide +kernel

theorem box27773_14_gram0_run : box27773_14_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649264a781) = box27773_14_gram0_run0 :=
  box27773_14_gram0_run0_eq

def box27773_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_run0 0 0 0 5 (121023470286590) false).map Grid.toRows)
def box27773_14_gram0_left : Option (Grid 12) := box27773_14_gram0_leftRows.map Grid.ofRows
theorem box27773_14_gram0_left_eq : splitChild? row27773Orientation.signs box27773_14_gram0_run0 0 0 0 5 (121023470286590) false = box27773_14_gram0_left := by decide +kernel

def box27773_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_run0 0 0 0 5 (121023470286590) true).map Grid.toRows)
def box27773_14_gram0_right : Option (Grid 12) := box27773_14_gram0_rightRows.map Grid.ofRows
theorem box27773_14_gram0_right_eq : splitChild? row27773Orientation.signs box27773_14_gram0_run0 0 0 0 5 (121023470286590) true = box27773_14_gram0_right := by decide +kernel

theorem box27773_14_gram1_run : box27773_14_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram0_left

def box27773_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_left 0 0 1 2 (92434832834617) false).map Grid.toRows)
def box27773_14_gram1_left : Option (Grid 12) := box27773_14_gram1_leftRows.map Grid.ofRows
theorem box27773_14_gram1_left_eq : splitChild? row27773Orientation.signs box27773_14_gram0_left 0 0 1 2 (92434832834617) false = box27773_14_gram1_left := by decide +kernel

def box27773_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_left 0 0 1 2 (92434832834617) true).map Grid.toRows)
def box27773_14_gram1_right : Option (Grid 12) := box27773_14_gram1_rightRows.map Grid.ofRows
theorem box27773_14_gram1_right_eq : splitChild? row27773Orientation.signs box27773_14_gram0_left 0 0 1 2 (92434832834617) true = box27773_14_gram1_right := by decide +kernel

theorem box27773_14_gram2_run : box27773_14_gram1_left.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram1_left :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram1_left

def box27773_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram1_left 0 0 0 5 (76870494558632) false).map Grid.toRows)
def box27773_14_gram2_left : Option (Grid 12) := box27773_14_gram2_leftRows.map Grid.ofRows
theorem box27773_14_gram2_left_eq : splitChild? row27773Orientation.signs box27773_14_gram1_left 0 0 0 5 (76870494558632) false = box27773_14_gram2_left := by decide +kernel

def box27773_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram1_left 0 0 0 5 (76870494558632) true).map Grid.toRows)
def box27773_14_gram2_right : Option (Grid 12) := box27773_14_gram2_rightRows.map Grid.ofRows
theorem box27773_14_gram2_right_eq : splitChild? row27773Orientation.signs box27773_14_gram1_left 0 0 0 5 (76870494558632) true = box27773_14_gram2_right := by decide +kernel

theorem box27773_14_gram10_run : box27773_14_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram2_right

def box27773_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram2_right 0 0 1 2 (60606597546663) false).map Grid.toRows)
def box27773_14_gram10_left : Option (Grid 12) := box27773_14_gram10_leftRows.map Grid.ofRows
theorem box27773_14_gram10_left_eq : splitChild? row27773Orientation.signs box27773_14_gram2_right 0 0 1 2 (60606597546663) false = box27773_14_gram10_left := by decide +kernel

def box27773_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram2_right 0 0 1 2 (60606597546663) true).map Grid.toRows)
def box27773_14_gram10_right : Option (Grid 12) := box27773_14_gram10_rightRows.map Grid.ofRows
theorem box27773_14_gram10_right_eq : splitChild? row27773Orientation.signs box27773_14_gram2_right 0 0 1 2 (60606597546663) true = box27773_14_gram10_right := by decide +kernel

def box27773_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
def box27773_14_gram22_run0 : Option (Grid 12) := box27773_14_gram22_run0Rows.map Grid.ofRows
theorem box27773_14_gram22_run0_eq : (box27773_14_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_14_gram22_run0 := by decide +kernel

theorem box27773_14_gram22_run : box27773_14_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_14_gram22_run0 :=
  box27773_14_gram22_run0_eq

def box27773_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram22_run0 0 0 0 5 (98946982422611) false).map Grid.toRows)
def box27773_14_gram22_left : Option (Grid 12) := box27773_14_gram22_leftRows.map Grid.ofRows
theorem box27773_14_gram22_left_eq : splitChild? row27773Orientation.signs box27773_14_gram22_run0 0 0 0 5 (98946982422611) false = box27773_14_gram22_left := by decide +kernel

def box27773_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram22_run0 0 0 0 5 (98946982422611) true).map Grid.toRows)
def box27773_14_gram22_right : Option (Grid 12) := box27773_14_gram22_rightRows.map Grid.ofRows
theorem box27773_14_gram22_right_eq : splitChild? row27773Orientation.signs box27773_14_gram22_run0 0 0 0 5 (98946982422611) true = box27773_14_gram22_right := by decide +kernel

theorem box27773_14_gram64_run : box27773_14_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram0_right

def box27773_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_right 0 0 1 2 (92434832834617) false).map Grid.toRows)
def box27773_14_gram64_left : Option (Grid 12) := box27773_14_gram64_leftRows.map Grid.ofRows
theorem box27773_14_gram64_left_eq : splitChild? row27773Orientation.signs box27773_14_gram0_right 0 0 1 2 (92434832834617) false = box27773_14_gram64_left := by decide +kernel

def box27773_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram0_right 0 0 1 2 (92434832834617) true).map Grid.toRows)
def box27773_14_gram64_right : Option (Grid 12) := box27773_14_gram64_rightRows.map Grid.ofRows
theorem box27773_14_gram64_right_eq : splitChild? row27773Orientation.signs box27773_14_gram0_right 0 0 1 2 (92434832834617) true = box27773_14_gram64_right := by decide +kernel

theorem box27773_14_gram65_run : box27773_14_gram64_left.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram64_left :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram64_left

def box27773_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram64_left 0 0 0 5 (165176446014548) false).map Grid.toRows)
def box27773_14_gram65_left : Option (Grid 12) := box27773_14_gram65_leftRows.map Grid.ofRows
theorem box27773_14_gram65_left_eq : splitChild? row27773Orientation.signs box27773_14_gram64_left 0 0 0 5 (165176446014548) false = box27773_14_gram65_left := by decide +kernel

def box27773_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram64_left 0 0 0 5 (165176446014548) true).map Grid.toRows)
def box27773_14_gram65_right : Option (Grid 12) := box27773_14_gram65_rightRows.map Grid.ofRows
theorem box27773_14_gram65_right_eq : splitChild? row27773Orientation.signs box27773_14_gram64_left 0 0 0 5 (165176446014548) true = box27773_14_gram65_right := by decide +kernel

def box27773_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram65_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_14_gram66_run0 : Option (Grid 12) := box27773_14_gram66_run0Rows.map Grid.ofRows
theorem box27773_14_gram66_run0_eq : (box27773_14_gram65_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_14_gram66_run0 := by decide +kernel

theorem box27773_14_gram66_run : box27773_14_gram65_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_14_gram66_run0 :=
  box27773_14_gram66_run0_eq

def box27773_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram66_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
def box27773_14_gram66_left : Option (Grid 12) := box27773_14_gram66_leftRows.map Grid.ofRows
theorem box27773_14_gram66_left_eq : splitChild? row27773Orientation.signs box27773_14_gram66_run0 0 0 1 2 (60606597546663) false = box27773_14_gram66_left := by decide +kernel

def box27773_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram66_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
def box27773_14_gram66_right : Option (Grid 12) := box27773_14_gram66_rightRows.map Grid.ofRows
theorem box27773_14_gram66_right_eq : splitChild? row27773Orientation.signs box27773_14_gram66_run0 0 0 1 2 (60606597546663) true = box27773_14_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
