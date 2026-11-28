module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_23_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208036396068240, 208221114021707)))).map Grid.toRows)
def box19941_23_start : Option (Grid 12) := box19941_23_startRows.map Grid.ofRows
theorem box19941_23_start_eq : (some (angleStart row19941Pattern row19941Cuts (208036396068240, 208221114021707))) = box19941_23_start := by decide +kernel

def box19941_23_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_start.bind (run row19941Orientation.signs 12 0x213032102153321021532130321021534371753121303210))).map Grid.toRows)
def box19941_23_gram0_run0 : Option (Grid 12) := box19941_23_gram0_run0Rows.map Grid.ofRows
theorem box19941_23_gram0_run0_eq : (box19941_23_start.bind (run row19941Orientation.signs 12 0x213032102153321021532130321021534371753121303210)) = box19941_23_gram0_run0 := by decide +kernel

theorem box19941_23_gram0_run : box19941_23_start.bind (run row19941Orientation.signs 12 0x213032102153321021532130321021534371753121303210) = box19941_23_gram0_run0 :=
  box19941_23_gram0_run0_eq

def box19941_23_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram0_run0 0 0 1 11 (117131468762084) false).map Grid.toRows)
def box19941_23_gram0_left : Option (Grid 12) := box19941_23_gram0_leftRows.map Grid.ofRows
theorem box19941_23_gram0_left_eq : splitChild? row19941Orientation.signs box19941_23_gram0_run0 0 0 1 11 (117131468762084) false = box19941_23_gram0_left := by decide +kernel

def box19941_23_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram0_run0 0 0 1 11 (117131468762084) true).map Grid.toRows)
def box19941_23_gram0_right : Option (Grid 12) := box19941_23_gram0_rightRows.map Grid.ofRows
theorem box19941_23_gram0_right_eq : splitChild? row19941Orientation.signs box19941_23_gram0_run0 0 0 1 11 (117131468762084) true = box19941_23_gram0_right := by decide +kernel

def box19941_23_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram0_left.bind (run row19941Orientation.signs 27 0x657163206120421072536052753260325021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_23_gram1_run0 : Option (Grid 12) := box19941_23_gram1_run0Rows.map Grid.ofRows
theorem box19941_23_gram1_run0_eq : (box19941_23_gram0_left.bind (run row19941Orientation.signs 27 0x657163206120421072536052753260325021823021303210215321303210215321303210215321303210215321303210215321303210)) = box19941_23_gram1_run0 := by decide +kernel

theorem box19941_23_gram1_run : box19941_23_gram0_left.bind (run row19941Orientation.signs 27 0x657163206120421072536052753260325021823021303210215321303210215321303210215321303210215321303210215321303210) = box19941_23_gram1_run0 :=
  box19941_23_gram1_run0_eq

def box19941_23_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_run0 0 0 3 11 (-117131468762085) false).map Grid.toRows)
def box19941_23_gram1_left : Option (Grid 12) := box19941_23_gram1_leftRows.map Grid.ofRows
theorem box19941_23_gram1_left_eq : splitChild? row19941Orientation.signs box19941_23_gram1_run0 0 0 3 11 (-117131468762085) false = box19941_23_gram1_left := by decide +kernel

def box19941_23_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_run0 0 0 3 11 (-117131468762085) true).map Grid.toRows)
def box19941_23_gram1_right : Option (Grid 12) := box19941_23_gram1_rightRows.map Grid.ofRows
theorem box19941_23_gram1_right_eq : splitChild? row19941Orientation.signs box19941_23_gram1_run0 0 0 3 11 (-117131468762085) true = box19941_23_gram1_right := by decide +kernel

theorem box19941_23_gram2_run : box19941_23_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram1_left

def box19941_23_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_left 0 0 4 11 (117131468762084) false).map Grid.toRows)
def box19941_23_gram2_left : Option (Grid 12) := box19941_23_gram2_leftRows.map Grid.ofRows
theorem box19941_23_gram2_left_eq : splitChild? row19941Orientation.signs box19941_23_gram1_left 0 0 4 11 (117131468762084) false = box19941_23_gram2_left := by decide +kernel

def box19941_23_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_left 0 0 4 11 (117131468762084) true).map Grid.toRows)
def box19941_23_gram2_right : Option (Grid 12) := box19941_23_gram2_rightRows.map Grid.ofRows
theorem box19941_23_gram2_right_eq : splitChild? row19941Orientation.signs box19941_23_gram1_left 0 0 4 11 (117131468762084) true = box19941_23_gram2_right := by decide +kernel

theorem box19941_23_gram3_run : box19941_23_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram2_left

def box19941_23_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram2_left 0 0 1 11 (71586646132273) false).map Grid.toRows)
def box19941_23_gram3_left : Option (Grid 12) := box19941_23_gram3_leftRows.map Grid.ofRows
theorem box19941_23_gram3_left_eq : splitChild? row19941Orientation.signs box19941_23_gram2_left 0 0 1 11 (71586646132273) false = box19941_23_gram3_left := by decide +kernel

def box19941_23_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram2_left 0 0 1 11 (71586646132273) true).map Grid.toRows)
def box19941_23_gram3_right : Option (Grid 12) := box19941_23_gram3_rightRows.map Grid.ofRows
theorem box19941_23_gram3_right_eq : splitChild? row19941Orientation.signs box19941_23_gram2_left 0 0 1 11 (71586646132273) true = box19941_23_gram3_right := by decide +kernel

theorem box19941_23_gram4_run : box19941_23_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram3_left

def box19941_23_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram3_left 0 0 3 11 (-162676291391896) false).map Grid.toRows)
def box19941_23_gram4_left : Option (Grid 12) := box19941_23_gram4_leftRows.map Grid.ofRows
theorem box19941_23_gram4_left_eq : splitChild? row19941Orientation.signs box19941_23_gram3_left 0 0 3 11 (-162676291391896) false = box19941_23_gram4_left := by decide +kernel

def box19941_23_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram3_left 0 0 3 11 (-162676291391896) true).map Grid.toRows)
def box19941_23_gram4_right : Option (Grid 12) := box19941_23_gram4_rightRows.map Grid.ofRows
theorem box19941_23_gram4_right_eq : splitChild? row19941Orientation.signs box19941_23_gram3_left 0 0 3 11 (-162676291391896) true = box19941_23_gram4_right := by decide +kernel

theorem box19941_23_gram10_run : box19941_23_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram4_right

def box19941_23_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram4_right 0 0 4 11 (71586646132273) false).map Grid.toRows)
def box19941_23_gram10_left : Option (Grid 12) := box19941_23_gram10_leftRows.map Grid.ofRows
theorem box19941_23_gram10_left_eq : splitChild? row19941Orientation.signs box19941_23_gram4_right 0 0 4 11 (71586646132273) false = box19941_23_gram10_left := by decide +kernel

def box19941_23_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram4_right 0 0 4 11 (71586646132273) true).map Grid.toRows)
def box19941_23_gram10_right : Option (Grid 12) := box19941_23_gram10_rightRows.map Grid.ofRows
theorem box19941_23_gram10_right_eq : splitChild? row19941Orientation.signs box19941_23_gram4_right 0 0 4 11 (71586646132273) true = box19941_23_gram10_right := by decide +kernel

theorem box19941_23_gram11_run : box19941_23_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram10_left

def box19941_23_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram10_left 0 0 1 11 (48814234817367) false).map Grid.toRows)
def box19941_23_gram11_left : Option (Grid 12) := box19941_23_gram11_leftRows.map Grid.ofRows
theorem box19941_23_gram11_left_eq : splitChild? row19941Orientation.signs box19941_23_gram10_left 0 0 1 11 (48814234817367) false = box19941_23_gram11_left := by decide +kernel

def box19941_23_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram10_left 0 0 1 11 (48814234817367) true).map Grid.toRows)
def box19941_23_gram11_right : Option (Grid 12) := box19941_23_gram11_rightRows.map Grid.ofRows
theorem box19941_23_gram11_right_eq : splitChild? row19941Orientation.signs box19941_23_gram10_left 0 0 1 11 (48814234817367) true = box19941_23_gram11_right := by decide +kernel

def box19941_23_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
def box19941_23_gram12_run0 : Option (Grid 12) := box19941_23_gram12_run0Rows.map Grid.ofRows
theorem box19941_23_gram12_run0_eq : (box19941_23_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_23_gram12_run0 := by decide +kernel

theorem box19941_23_gram12_run : box19941_23_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_23_gram12_run0 :=
  box19941_23_gram12_run0_eq

def box19941_23_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram12_run0 0 0 3 11 (-139903880076991) false).map Grid.toRows)
def box19941_23_gram12_left : Option (Grid 12) := box19941_23_gram12_leftRows.map Grid.ofRows
theorem box19941_23_gram12_left_eq : splitChild? row19941Orientation.signs box19941_23_gram12_run0 0 0 3 11 (-139903880076991) false = box19941_23_gram12_left := by decide +kernel

def box19941_23_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram12_run0 0 0 3 11 (-139903880076991) true).map Grid.toRows)
def box19941_23_gram12_right : Option (Grid 12) := box19941_23_gram12_rightRows.map Grid.ofRows
theorem box19941_23_gram12_right_eq : splitChild? row19941Orientation.signs box19941_23_gram12_run0 0 0 3 11 (-139903880076991) true = box19941_23_gram12_right := by decide +kernel

theorem box19941_23_gram36_run : box19941_23_gram12_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram12_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram12_right

def box19941_23_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram12_right 0 0 4 11 (48814234817367) false).map Grid.toRows)
def box19941_23_gram36_left : Option (Grid 12) := box19941_23_gram36_leftRows.map Grid.ofRows
theorem box19941_23_gram36_left_eq : splitChild? row19941Orientation.signs box19941_23_gram12_right 0 0 4 11 (48814234817367) false = box19941_23_gram36_left := by decide +kernel

def box19941_23_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram12_right 0 0 4 11 (48814234817367) true).map Grid.toRows)
def box19941_23_gram36_right : Option (Grid 12) := box19941_23_gram36_rightRows.map Grid.ofRows
theorem box19941_23_gram36_right_eq : splitChild? row19941Orientation.signs box19941_23_gram12_right 0 0 4 11 (48814234817367) true = box19941_23_gram36_right := by decide +kernel

theorem box19941_23_gram65_run : box19941_23_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram11_right

def box19941_23_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram11_right 0 0 3 11 (-139903880076991) false).map Grid.toRows)
def box19941_23_gram65_left : Option (Grid 12) := box19941_23_gram65_leftRows.map Grid.ofRows
theorem box19941_23_gram65_left_eq : splitChild? row19941Orientation.signs box19941_23_gram11_right 0 0 3 11 (-139903880076991) false = box19941_23_gram65_left := by decide +kernel

def box19941_23_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram11_right 0 0 3 11 (-139903880076991) true).map Grid.toRows)
def box19941_23_gram65_right : Option (Grid 12) := box19941_23_gram65_rightRows.map Grid.ofRows
theorem box19941_23_gram65_right_eq : splitChild? row19941Orientation.signs box19941_23_gram11_right 0 0 3 11 (-139903880076991) true = box19941_23_gram65_right := by decide +kernel

theorem box19941_23_gram81_run : box19941_23_gram65_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram65_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram65_right

def box19941_23_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram65_right 0 0 4 11 (48814234817367) false).map Grid.toRows)
def box19941_23_gram81_left : Option (Grid 12) := box19941_23_gram81_leftRows.map Grid.ofRows
theorem box19941_23_gram81_left_eq : splitChild? row19941Orientation.signs box19941_23_gram65_right 0 0 4 11 (48814234817367) false = box19941_23_gram81_left := by decide +kernel

def box19941_23_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram65_right 0 0 4 11 (48814234817367) true).map Grid.toRows)
def box19941_23_gram81_right : Option (Grid 12) := box19941_23_gram81_rightRows.map Grid.ofRows
theorem box19941_23_gram81_right_eq : splitChild? row19941Orientation.signs box19941_23_gram65_right 0 0 4 11 (48814234817367) true = box19941_23_gram81_right := by decide +kernel

theorem box19941_23_gram82_run : box19941_23_gram81_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram81_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram81_left

def box19941_23_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram81_left 0 0 1 11 (60200440474820) false).map Grid.toRows)
def box19941_23_gram82_left : Option (Grid 12) := box19941_23_gram82_leftRows.map Grid.ofRows
theorem box19941_23_gram82_left_eq : splitChild? row19941Orientation.signs box19941_23_gram81_left 0 0 1 11 (60200440474820) false = box19941_23_gram82_left := by decide +kernel

def box19941_23_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram81_left 0 0 1 11 (60200440474820) true).map Grid.toRows)
def box19941_23_gram82_right : Option (Grid 12) := box19941_23_gram82_rightRows.map Grid.ofRows
theorem box19941_23_gram82_right_eq : splitChild? row19941Orientation.signs box19941_23_gram81_left 0 0 1 11 (60200440474820) true = box19941_23_gram82_right := by decide +kernel

theorem box19941_23_gram161_run : box19941_23_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram3_right

def box19941_23_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram3_right 0 0 4 11 (71586646132273) false).map Grid.toRows)
def box19941_23_gram161_left : Option (Grid 12) := box19941_23_gram161_leftRows.map Grid.ofRows
theorem box19941_23_gram161_left_eq : splitChild? row19941Orientation.signs box19941_23_gram3_right 0 0 4 11 (71586646132273) false = box19941_23_gram161_left := by decide +kernel

def box19941_23_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram3_right 0 0 4 11 (71586646132273) true).map Grid.toRows)
def box19941_23_gram161_right : Option (Grid 12) := box19941_23_gram161_rightRows.map Grid.ofRows
theorem box19941_23_gram161_right_eq : splitChild? row19941Orientation.signs box19941_23_gram3_right 0 0 4 11 (71586646132273) true = box19941_23_gram161_right := by decide +kernel

theorem box19941_23_gram162_run : box19941_23_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram161_left

def box19941_23_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram161_left 0 0 1 11 (94359057447178) false).map Grid.toRows)
def box19941_23_gram162_left : Option (Grid 12) := box19941_23_gram162_leftRows.map Grid.ofRows
theorem box19941_23_gram162_left_eq : splitChild? row19941Orientation.signs box19941_23_gram161_left 0 0 1 11 (94359057447178) false = box19941_23_gram162_left := by decide +kernel

def box19941_23_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram161_left 0 0 1 11 (94359057447178) true).map Grid.toRows)
def box19941_23_gram162_right : Option (Grid 12) := box19941_23_gram162_rightRows.map Grid.ofRows
theorem box19941_23_gram162_right_eq : splitChild? row19941Orientation.signs box19941_23_gram161_left 0 0 1 11 (94359057447178) true = box19941_23_gram162_right := by decide +kernel

def box19941_23_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram162_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
def box19941_23_gram163_run0 : Option (Grid 12) := box19941_23_gram163_run0Rows.map Grid.ofRows
theorem box19941_23_gram163_run0_eq : (box19941_23_gram162_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_23_gram163_run0 := by decide +kernel

theorem box19941_23_gram163_run : box19941_23_gram162_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_23_gram163_run0 :=
  box19941_23_gram163_run0_eq

def box19941_23_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram163_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
def box19941_23_gram163_left : Option (Grid 12) := box19941_23_gram163_leftRows.map Grid.ofRows
theorem box19941_23_gram163_left_eq : splitChild? row19941Orientation.signs box19941_23_gram163_run0 0 0 4 11 (48814234817367) false = box19941_23_gram163_left := by decide +kernel

def box19941_23_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram163_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
def box19941_23_gram163_right : Option (Grid 12) := box19941_23_gram163_rightRows.map Grid.ofRows
theorem box19941_23_gram163_right_eq : splitChild? row19941Orientation.signs box19941_23_gram163_run0 0 0 4 11 (48814234817367) true = box19941_23_gram163_right := by decide +kernel

theorem box19941_23_gram215_run : box19941_23_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram1_right

def box19941_23_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_right 0 0 4 11 (117131468762084) false).map Grid.toRows)
def box19941_23_gram215_left : Option (Grid 12) := box19941_23_gram215_leftRows.map Grid.ofRows
theorem box19941_23_gram215_left_eq : splitChild? row19941Orientation.signs box19941_23_gram1_right 0 0 4 11 (117131468762084) false = box19941_23_gram215_left := by decide +kernel

def box19941_23_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram1_right 0 0 4 11 (117131468762084) true).map Grid.toRows)
def box19941_23_gram215_right : Option (Grid 12) := box19941_23_gram215_rightRows.map Grid.ofRows
theorem box19941_23_gram215_right_eq : splitChild? row19941Orientation.signs box19941_23_gram1_right 0 0 4 11 (117131468762084) true = box19941_23_gram215_right := by decide +kernel

theorem box19941_23_gram216_run : box19941_23_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram215_left

def box19941_23_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram215_left 0 0 3 11 (-71586646132274) false).map Grid.toRows)
def box19941_23_gram216_left : Option (Grid 12) := box19941_23_gram216_leftRows.map Grid.ofRows
theorem box19941_23_gram216_left_eq : splitChild? row19941Orientation.signs box19941_23_gram215_left 0 0 3 11 (-71586646132274) false = box19941_23_gram216_left := by decide +kernel

def box19941_23_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram215_left 0 0 3 11 (-71586646132274) true).map Grid.toRows)
def box19941_23_gram216_right : Option (Grid 12) := box19941_23_gram216_rightRows.map Grid.ofRows
theorem box19941_23_gram216_right_eq : splitChild? row19941Orientation.signs box19941_23_gram215_left 0 0 3 11 (-71586646132274) true = box19941_23_gram216_right := by decide +kernel

theorem box19941_23_gram217_run : box19941_23_gram216_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram216_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram216_left

def box19941_23_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram216_left 0 0 1 11 (71586646132273) false).map Grid.toRows)
def box19941_23_gram217_left : Option (Grid 12) := box19941_23_gram217_leftRows.map Grid.ofRows
theorem box19941_23_gram217_left_eq : splitChild? row19941Orientation.signs box19941_23_gram216_left 0 0 1 11 (71586646132273) false = box19941_23_gram217_left := by decide +kernel

def box19941_23_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram216_left 0 0 1 11 (71586646132273) true).map Grid.toRows)
def box19941_23_gram217_right : Option (Grid 12) := box19941_23_gram217_rightRows.map Grid.ofRows
theorem box19941_23_gram217_right_eq : splitChild? row19941Orientation.signs box19941_23_gram216_left 0 0 1 11 (71586646132273) true = box19941_23_gram217_right := by decide +kernel

theorem box19941_23_gram271_run : box19941_23_gram217_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram217_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram217_right

def box19941_23_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram217_right 0 0 4 11 (71586646132273) false).map Grid.toRows)
def box19941_23_gram271_left : Option (Grid 12) := box19941_23_gram271_leftRows.map Grid.ofRows
theorem box19941_23_gram271_left_eq : splitChild? row19941Orientation.signs box19941_23_gram217_right 0 0 4 11 (71586646132273) false = box19941_23_gram271_left := by decide +kernel

def box19941_23_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram217_right 0 0 4 11 (71586646132273) true).map Grid.toRows)
def box19941_23_gram271_right : Option (Grid 12) := box19941_23_gram271_rightRows.map Grid.ofRows
theorem box19941_23_gram271_right_eq : splitChild? row19941Orientation.signs box19941_23_gram217_right 0 0 4 11 (71586646132273) true = box19941_23_gram271_right := by decide +kernel

theorem box19941_23_gram272_run : box19941_23_gram271_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram271_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram271_left

def box19941_23_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram271_left 0 0 1 11 (94359057447178) false).map Grid.toRows)
def box19941_23_gram272_left : Option (Grid 12) := box19941_23_gram272_leftRows.map Grid.ofRows
theorem box19941_23_gram272_left_eq : splitChild? row19941Orientation.signs box19941_23_gram271_left 0 0 1 11 (94359057447178) false = box19941_23_gram272_left := by decide +kernel

def box19941_23_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram271_left 0 0 1 11 (94359057447178) true).map Grid.toRows)
def box19941_23_gram272_right : Option (Grid 12) := box19941_23_gram272_rightRows.map Grid.ofRows
theorem box19941_23_gram272_right_eq : splitChild? row19941Orientation.signs box19941_23_gram271_left 0 0 1 11 (94359057447178) true = box19941_23_gram272_right := by decide +kernel

def box19941_23_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram272_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
def box19941_23_gram273_run0 : Option (Grid 12) := box19941_23_gram273_run0Rows.map Grid.ofRows
theorem box19941_23_gram273_run0_eq : (box19941_23_gram272_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_23_gram273_run0 := by decide +kernel

theorem box19941_23_gram273_run : box19941_23_gram272_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_23_gram273_run0 :=
  box19941_23_gram273_run0_eq

def box19941_23_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram273_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
def box19941_23_gram273_left : Option (Grid 12) := box19941_23_gram273_leftRows.map Grid.ofRows
theorem box19941_23_gram273_left_eq : splitChild? row19941Orientation.signs box19941_23_gram273_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram273_left := by decide +kernel

def box19941_23_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram273_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
def box19941_23_gram273_right : Option (Grid 12) := box19941_23_gram273_rightRows.map Grid.ofRows
theorem box19941_23_gram273_right_eq : splitChild? row19941Orientation.signs box19941_23_gram273_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram273_right := by decide +kernel

theorem box19941_23_gram274_run : box19941_23_gram273_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram273_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram273_left

def box19941_23_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram273_left 0 0 4 11 (48814234817367) false).map Grid.toRows)
def box19941_23_gram274_left : Option (Grid 12) := box19941_23_gram274_leftRows.map Grid.ofRows
theorem box19941_23_gram274_left_eq : splitChild? row19941Orientation.signs box19941_23_gram273_left 0 0 4 11 (48814234817367) false = box19941_23_gram274_left := by decide +kernel

def box19941_23_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram273_left 0 0 4 11 (48814234817367) true).map Grid.toRows)
def box19941_23_gram274_right : Option (Grid 12) := box19941_23_gram274_rightRows.map Grid.ofRows
theorem box19941_23_gram274_right_eq : splitChild? row19941Orientation.signs box19941_23_gram273_left 0 0 4 11 (48814234817367) true = box19941_23_gram274_right := by decide +kernel

def box19941_23_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram0_right.bind (run row19941Orientation.signs 29 0x6571213061204210321072536153215360526032b251502121306320321021536052502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_23_gram390_run0 : Option (Grid 12) := box19941_23_gram390_run0Rows.map Grid.ofRows
theorem box19941_23_gram390_run0_eq : (box19941_23_gram0_right.bind (run row19941Orientation.signs 29 0x6571213061204210321072536153215360526032b251502121306320321021536052502121303210215321303210215321303210215321303210)) = box19941_23_gram390_run0 := by decide +kernel

theorem box19941_23_gram390_run : box19941_23_gram0_right.bind (run row19941Orientation.signs 29 0x6571213061204210321072536153215360526032b251502121306320321021536052502121303210215321303210215321303210215321303210) = box19941_23_gram390_run0 :=
  box19941_23_gram390_run0_eq

def box19941_23_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_run0 0 0 4 11 (117131468762084) false).map Grid.toRows)
def box19941_23_gram390_left : Option (Grid 12) := box19941_23_gram390_leftRows.map Grid.ofRows
theorem box19941_23_gram390_left_eq : splitChild? row19941Orientation.signs box19941_23_gram390_run0 0 0 4 11 (117131468762084) false = box19941_23_gram390_left := by decide +kernel

def box19941_23_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_run0 0 0 4 11 (117131468762084) true).map Grid.toRows)
def box19941_23_gram390_right : Option (Grid 12) := box19941_23_gram390_rightRows.map Grid.ofRows
theorem box19941_23_gram390_right_eq : splitChild? row19941Orientation.signs box19941_23_gram390_run0 0 0 4 11 (117131468762084) true = box19941_23_gram390_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
