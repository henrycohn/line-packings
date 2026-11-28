module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12133_14_start : Option (Grid 12) := box12133_14_startRows.map Grid.ofRows
theorem box12133_14_start_eq : (some (angleStart row12133Pattern row12133Cuts (208959985835573, 209329421742506))) = box12133_14_start := by decide +kernel

def box12133_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_start.bind (run row12133Orientation.signs 17 0x612021303210213032102130321021303210213032102130321084b987b3b083b173))).map Grid.toRows)
def box12133_14_gram0_run0 : Option (Grid 12) := box12133_14_gram0_run0Rows.map Grid.ofRows
theorem box12133_14_gram0_run0_eq : (box12133_14_start.bind (run row12133Orientation.signs 17 0x612021303210213032102130321021303210213032102130321084b987b3b083b173)) = box12133_14_gram0_run0 := by decide +kernel

theorem box12133_14_gram0_run : box12133_14_start.bind (run row12133Orientation.signs 17 0x612021303210213032102130321021303210213032102130321084b987b3b083b173) = box12133_14_gram0_run0 :=
  box12133_14_gram0_run0_eq

def box12133_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram0_run0 0 0 1 10 (119053892000608) false).map Grid.toRows)
def box12133_14_gram0_left : Option (Grid 12) := box12133_14_gram0_leftRows.map Grid.ofRows
theorem box12133_14_gram0_left_eq : splitChild? row12133Orientation.signs box12133_14_gram0_run0 0 0 1 10 (119053892000608) false = box12133_14_gram0_left := by decide +kernel

def box12133_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram0_run0 0 0 1 10 (119053892000608) true).map Grid.toRows)
def box12133_14_gram0_right : Option (Grid 12) := box12133_14_gram0_rightRows.map Grid.ofRows
theorem box12133_14_gram0_right_eq : splitChild? row12133Orientation.signs box12133_14_gram0_run0 0 0 1 10 (119053892000608) true = box12133_14_gram0_right := by decide +kernel

theorem box12133_14_gram1_run : box12133_14_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram0_left

def box12133_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram0_left 0 0 1 8 (121023470286590) false).map Grid.toRows)
def box12133_14_gram1_left : Option (Grid 12) := box12133_14_gram1_leftRows.map Grid.ofRows
theorem box12133_14_gram1_left_eq : splitChild? row12133Orientation.signs box12133_14_gram0_left 0 0 1 8 (121023470286590) false = box12133_14_gram1_left := by decide +kernel

def box12133_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram0_left 0 0 1 8 (121023470286590) true).map Grid.toRows)
def box12133_14_gram1_right : Option (Grid 12) := box12133_14_gram1_rightRows.map Grid.ofRows
theorem box12133_14_gram1_right_eq : splitChild? row12133Orientation.signs box12133_14_gram0_left 0 0 1 8 (121023470286590) true = box12133_14_gram1_right := by decide +kernel

theorem box12133_14_gram2_run : box12133_14_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram1_left

def box12133_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram1_left 0 0 4 8 (103904103528703) false).map Grid.toRows)
def box12133_14_gram2_left : Option (Grid 12) := box12133_14_gram2_leftRows.map Grid.ofRows
theorem box12133_14_gram2_left_eq : splitChild? row12133Orientation.signs box12133_14_gram1_left 0 0 4 8 (103904103528703) false = box12133_14_gram2_left := by decide +kernel

def box12133_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram1_left 0 0 4 8 (103904103528703) true).map Grid.toRows)
def box12133_14_gram2_right : Option (Grid 12) := box12133_14_gram2_rightRows.map Grid.ofRows
theorem box12133_14_gram2_right_eq : splitChild? row12133Orientation.signs box12133_14_gram1_left 0 0 4 8 (103904103528703) true = box12133_14_gram2_right := by decide +kernel

def box12133_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_14_gram3_run0 : Option (Grid 12) := box12133_14_gram3_run0Rows.map Grid.ofRows
theorem box12133_14_gram3_run0_eq : (box12133_14_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_14_gram3_run0 := by decide +kernel

theorem box12133_14_gram3_run : box12133_14_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_14_gram3_run0 :=
  box12133_14_gram3_run0_eq

def box12133_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram3_run0 0 0 1 10 (73916127129659) false).map Grid.toRows)
def box12133_14_gram3_left : Option (Grid 12) := box12133_14_gram3_leftRows.map Grid.ofRows
theorem box12133_14_gram3_left_eq : splitChild? row12133Orientation.signs box12133_14_gram3_run0 0 0 1 10 (73916127129659) false = box12133_14_gram3_left := by decide +kernel

def box12133_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram3_run0 0 0 1 10 (73916127129659) true).map Grid.toRows)
def box12133_14_gram3_right : Option (Grid 12) := box12133_14_gram3_rightRows.map Grid.ofRows
theorem box12133_14_gram3_right_eq : splitChild? row12133Orientation.signs box12133_14_gram3_run0 0 0 1 10 (73916127129659) true = box12133_14_gram3_right := by decide +kernel

theorem box12133_14_gram31_run : box12133_14_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram3_right

def box12133_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram3_right 0 0 1 8 (76870494558632) false).map Grid.toRows)
def box12133_14_gram31_left : Option (Grid 12) := box12133_14_gram31_leftRows.map Grid.ofRows
theorem box12133_14_gram31_left_eq : splitChild? row12133Orientation.signs box12133_14_gram3_right 0 0 1 8 (76870494558632) false = box12133_14_gram31_left := by decide +kernel

def box12133_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram3_right 0 0 1 8 (76870494558632) true).map Grid.toRows)
def box12133_14_gram31_right : Option (Grid 12) := box12133_14_gram31_rightRows.map Grid.ofRows
theorem box12133_14_gram31_right_eq : splitChild? row12133Orientation.signs box12133_14_gram3_right 0 0 1 8 (76870494558632) true = box12133_14_gram31_right := by decide +kernel

theorem box12133_14_gram43_run : box12133_14_gram31_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram31_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram31_right

def box12133_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram31_right 0 0 4 8 (66341232893706) false).map Grid.toRows)
def box12133_14_gram43_left : Option (Grid 12) := box12133_14_gram43_leftRows.map Grid.ofRows
theorem box12133_14_gram43_left_eq : splitChild? row12133Orientation.signs box12133_14_gram31_right 0 0 4 8 (66341232893706) false = box12133_14_gram43_left := by decide +kernel

def box12133_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram31_right 0 0 4 8 (66341232893706) true).map Grid.toRows)
def box12133_14_gram43_right : Option (Grid 12) := box12133_14_gram43_rightRows.map Grid.ofRows
theorem box12133_14_gram43_right_eq : splitChild? row12133Orientation.signs box12133_14_gram31_right 0 0 4 8 (66341232893706) true = box12133_14_gram43_right := by decide +kernel

theorem box12133_14_gram89_run : box12133_14_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram1_right

def box12133_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram1_right 0 0 4 8 (103904103528703) false).map Grid.toRows)
def box12133_14_gram89_left : Option (Grid 12) := box12133_14_gram89_leftRows.map Grid.ofRows
theorem box12133_14_gram89_left_eq : splitChild? row12133Orientation.signs box12133_14_gram1_right 0 0 4 8 (103904103528703) false = box12133_14_gram89_left := by decide +kernel

def box12133_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram1_right 0 0 4 8 (103904103528703) true).map Grid.toRows)
def box12133_14_gram89_right : Option (Grid 12) := box12133_14_gram89_rightRows.map Grid.ofRows
theorem box12133_14_gram89_right_eq : splitChild? row12133Orientation.signs box12133_14_gram1_right 0 0 4 8 (103904103528703) true = box12133_14_gram89_right := by decide +kernel

theorem box12133_14_gram90_run : box12133_14_gram89_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram89_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram89_left

def box12133_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram89_left 0 0 1 10 (73916127129659) false).map Grid.toRows)
def box12133_14_gram90_left : Option (Grid 12) := box12133_14_gram90_leftRows.map Grid.ofRows
theorem box12133_14_gram90_left_eq : splitChild? row12133Orientation.signs box12133_14_gram89_left 0 0 1 10 (73916127129659) false = box12133_14_gram90_left := by decide +kernel

def box12133_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram89_left 0 0 1 10 (73916127129659) true).map Grid.toRows)
def box12133_14_gram90_right : Option (Grid 12) := box12133_14_gram90_rightRows.map Grid.ofRows
theorem box12133_14_gram90_right_eq : splitChild? row12133Orientation.signs box12133_14_gram89_left 0 0 1 10 (73916127129659) true = box12133_14_gram90_right := by decide +kernel

theorem box12133_14_gram91_run : box12133_14_gram90_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram90_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram90_left

def box12133_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram90_left 0 0 1 8 (165176446014548) false).map Grid.toRows)
def box12133_14_gram91_left : Option (Grid 12) := box12133_14_gram91_leftRows.map Grid.ofRows
theorem box12133_14_gram91_left_eq : splitChild? row12133Orientation.signs box12133_14_gram90_left 0 0 1 8 (165176446014548) false = box12133_14_gram91_left := by decide +kernel

def box12133_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram90_left 0 0 1 8 (165176446014548) true).map Grid.toRows)
def box12133_14_gram91_right : Option (Grid 12) := box12133_14_gram91_rightRows.map Grid.ofRows
theorem box12133_14_gram91_right_eq : splitChild? row12133Orientation.signs box12133_14_gram90_left 0 0 1 8 (165176446014548) true = box12133_14_gram91_right := by decide +kernel

theorem box12133_14_gram92_run : box12133_14_gram91_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram91_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram91_left

def box12133_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram91_left 0 0 4 8 (66341232893706) false).map Grid.toRows)
def box12133_14_gram92_left : Option (Grid 12) := box12133_14_gram92_leftRows.map Grid.ofRows
theorem box12133_14_gram92_left_eq : splitChild? row12133Orientation.signs box12133_14_gram91_left 0 0 4 8 (66341232893706) false = box12133_14_gram92_left := by decide +kernel

def box12133_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram91_left 0 0 4 8 (66341232893706) true).map Grid.toRows)
def box12133_14_gram92_right : Option (Grid 12) := box12133_14_gram92_rightRows.map Grid.ofRows
theorem box12133_14_gram92_right_eq : splitChild? row12133Orientation.signs box12133_14_gram91_left 0 0 4 8 (66341232893706) true = box12133_14_gram92_right := by decide +kernel

def box12133_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram91_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_14_gram157_run0 : Option (Grid 12) := box12133_14_gram157_run0Rows.map Grid.ofRows
theorem box12133_14_gram157_run0_eq : (box12133_14_gram91_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_14_gram157_run0 := by decide +kernel

theorem box12133_14_gram157_run : box12133_14_gram91_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_14_gram157_run0 :=
  box12133_14_gram157_run0_eq

def box12133_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram157_run0 0 0 4 8 (69531806080851) false).map Grid.toRows)
def box12133_14_gram157_left : Option (Grid 12) := box12133_14_gram157_leftRows.map Grid.ofRows
theorem box12133_14_gram157_left_eq : splitChild? row12133Orientation.signs box12133_14_gram157_run0 0 0 4 8 (69531806080851) false = box12133_14_gram157_left := by decide +kernel

def box12133_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram157_run0 0 0 4 8 (69531806080851) true).map Grid.toRows)
def box12133_14_gram157_right : Option (Grid 12) := box12133_14_gram157_rightRows.map Grid.ofRows
theorem box12133_14_gram157_right_eq : splitChild? row12133Orientation.signs box12133_14_gram157_run0 0 0 4 8 (69531806080851) true = box12133_14_gram157_right := by decide +kernel

def box12133_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram157_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
def box12133_14_gram169_run0 : Option (Grid 12) := box12133_14_gram169_run0Rows.map Grid.ofRows
theorem box12133_14_gram169_run0_eq : (box12133_14_gram157_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_14_gram169_run0 := by decide +kernel

theorem box12133_14_gram169_run : box12133_14_gram157_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_14_gram169_run0 :=
  box12133_14_gram169_run0_eq

def box12133_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram169_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
def box12133_14_gram169_left : Option (Grid 12) := box12133_14_gram169_leftRows.map Grid.ofRows
theorem box12133_14_gram169_left_eq : splitChild? row12133Orientation.signs box12133_14_gram169_run0 0 0 1 10 (51347244694184) false = box12133_14_gram169_left := by decide +kernel

def box12133_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram169_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
def box12133_14_gram169_right : Option (Grid 12) := box12133_14_gram169_rightRows.map Grid.ofRows
theorem box12133_14_gram169_right_eq : splitChild? row12133Orientation.signs box12133_14_gram169_run0 0 0 1 10 (51347244694184) true = box12133_14_gram169_right := by decide +kernel

def box12133_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram169_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
def box12133_14_gram170_run0 : Option (Grid 12) := box12133_14_gram170_run0Rows.map Grid.ofRows
theorem box12133_14_gram170_run0_eq : (box12133_14_gram169_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram170_run0 := by decide +kernel

theorem box12133_14_gram170_run : box12133_14_gram169_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram170_run0 :=
  box12133_14_gram170_run0_eq

def box12133_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram170_run0 0 0 1 8 (187252933878527) false).map Grid.toRows)
def box12133_14_gram170_left : Option (Grid 12) := box12133_14_gram170_leftRows.map Grid.ofRows
theorem box12133_14_gram170_left_eq : splitChild? row12133Orientation.signs box12133_14_gram170_run0 0 0 1 8 (187252933878527) false = box12133_14_gram170_left := by decide +kernel

def box12133_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram170_run0 0 0 1 8 (187252933878527) true).map Grid.toRows)
def box12133_14_gram170_right : Option (Grid 12) := box12133_14_gram170_rightRows.map Grid.ofRows
theorem box12133_14_gram170_right_eq : splitChild? row12133Orientation.signs box12133_14_gram170_run0 0 0 1 8 (187252933878527) true = box12133_14_gram170_right := by decide +kernel

theorem box12133_14_gram204_run : box12133_14_gram90_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram90_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram90_right

def box12133_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram90_right 0 0 1 8 (165176446014548) false).map Grid.toRows)
def box12133_14_gram204_left : Option (Grid 12) := box12133_14_gram204_leftRows.map Grid.ofRows
theorem box12133_14_gram204_left_eq : splitChild? row12133Orientation.signs box12133_14_gram90_right 0 0 1 8 (165176446014548) false = box12133_14_gram204_left := by decide +kernel

def box12133_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram90_right 0 0 1 8 (165176446014548) true).map Grid.toRows)
def box12133_14_gram204_right : Option (Grid 12) := box12133_14_gram204_rightRows.map Grid.ofRows
theorem box12133_14_gram204_right_eq : splitChild? row12133Orientation.signs box12133_14_gram90_right 0 0 1 8 (165176446014548) true = box12133_14_gram204_right := by decide +kernel

def box12133_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_14_gram270_run0 : Option (Grid 12) := box12133_14_gram270_run0Rows.map Grid.ofRows
theorem box12133_14_gram270_run0_eq : (box12133_14_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_14_gram270_run0 := by decide +kernel

theorem box12133_14_gram270_run : box12133_14_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_14_gram270_run0 :=
  box12133_14_gram270_run0_eq

def box12133_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_run0 0 0 1 8 (121023470286590) false).map Grid.toRows)
def box12133_14_gram270_left : Option (Grid 12) := box12133_14_gram270_leftRows.map Grid.ofRows
theorem box12133_14_gram270_left_eq : splitChild? row12133Orientation.signs box12133_14_gram270_run0 0 0 1 8 (121023470286590) false = box12133_14_gram270_left := by decide +kernel

def box12133_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_run0 0 0 1 8 (121023470286590) true).map Grid.toRows)
def box12133_14_gram270_right : Option (Grid 12) := box12133_14_gram270_rightRows.map Grid.ofRows
theorem box12133_14_gram270_right_eq : splitChild? row12133Orientation.signs box12133_14_gram270_run0 0 0 1 8 (121023470286590) true = box12133_14_gram270_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
