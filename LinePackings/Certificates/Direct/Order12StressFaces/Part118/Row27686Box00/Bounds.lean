module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (203787883138514, 203972601091980)))).map Grid.toRows)
def box27686_0_start : Option (Grid 12) := box27686_0_startRows.map Grid.ofRows
theorem box27686_0_start_eq : (some (angleStart row27686Pattern row27686Cuts (203787883138514, 203972601091980))) = box27686_0_start := by decide +kernel

def box27686_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130))).map Grid.toRows)
def box27686_0_gram0_run0 : Option (Grid 12) := box27686_0_gram0_run0Rows.map Grid.ofRows
theorem box27686_0_gram0_run0_eq : (box27686_0_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130)) = box27686_0_gram0_run0 := by decide +kernel

theorem box27686_0_gram0_run : box27686_0_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130) = box27686_0_gram0_run0 :=
  box27686_0_gram0_run0_eq

def box27686_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_run0 0 0 3 7 (9464931815219) false).map Grid.toRows)
def box27686_0_gram0_left : Option (Grid 12) := box27686_0_gram0_leftRows.map Grid.ofRows
theorem box27686_0_gram0_left_eq : splitChild? row27686Orientation.signs box27686_0_gram0_run0 0 0 3 7 (9464931815219) false = box27686_0_gram0_left := by decide +kernel

def box27686_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_run0 0 0 3 7 (9464931815219) true).map Grid.toRows)
def box27686_0_gram0_right : Option (Grid 12) := box27686_0_gram0_rightRows.map Grid.ofRows
theorem box27686_0_gram0_right_eq : splitChild? row27686Orientation.signs box27686_0_gram0_run0 0 0 3 7 (9464931815219) true = box27686_0_gram0_right := by decide +kernel

theorem box27686_0_gram1_run : box27686_0_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram0_left

def box27686_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_left 0 0 3 7 (-87788902823161) false).map Grid.toRows)
def box27686_0_gram1_left : Option (Grid 12) := box27686_0_gram1_leftRows.map Grid.ofRows
theorem box27686_0_gram1_left_eq : splitChild? row27686Orientation.signs box27686_0_gram0_left 0 0 3 7 (-87788902823161) false = box27686_0_gram1_left := by decide +kernel

def box27686_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_left 0 0 3 7 (-87788902823161) true).map Grid.toRows)
def box27686_0_gram1_right : Option (Grid 12) := box27686_0_gram1_rightRows.map Grid.ofRows
theorem box27686_0_gram1_right_eq : splitChild? row27686Orientation.signs box27686_0_gram0_left 0 0 3 7 (-87788902823161) true = box27686_0_gram1_right := by decide +kernel

theorem box27686_0_gram15_run : box27686_0_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram1_right

def box27686_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram1_right 0 0 1 7 (-108791239582945) false).map Grid.toRows)
def box27686_0_gram15_left : Option (Grid 12) := box27686_0_gram15_leftRows.map Grid.ofRows
theorem box27686_0_gram15_left_eq : splitChild? row27686Orientation.signs box27686_0_gram1_right 0 0 1 7 (-108791239582945) false = box27686_0_gram15_left := by decide +kernel

def box27686_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram1_right 0 0 1 7 (-108791239582945) true).map Grid.toRows)
def box27686_0_gram15_right : Option (Grid 12) := box27686_0_gram15_rightRows.map Grid.ofRows
theorem box27686_0_gram15_right_eq : splitChild? row27686Orientation.signs box27686_0_gram1_right 0 0 1 7 (-108791239582945) true = box27686_0_gram15_right := by decide +kernel

def box27686_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram15_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_0_gram16_run0 : Option (Grid 12) := box27686_0_gram16_run0Rows.map Grid.ofRows
theorem box27686_0_gram16_run0_eq : (box27686_0_gram15_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_0_gram16_run0 := by decide +kernel

theorem box27686_0_gram16_run : box27686_0_gram15_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_0_gram16_run0 :=
  box27686_0_gram16_run0_eq

def box27686_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_run0 0 0 1 10 (108791239582945) false).map Grid.toRows)
def box27686_0_gram16_left : Option (Grid 12) := box27686_0_gram16_leftRows.map Grid.ofRows
theorem box27686_0_gram16_left_eq : splitChild? row27686Orientation.signs box27686_0_gram16_run0 0 0 1 10 (108791239582945) false = box27686_0_gram16_left := by decide +kernel

def box27686_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_run0 0 0 1 10 (108791239582945) true).map Grid.toRows)
def box27686_0_gram16_right : Option (Grid 12) := box27686_0_gram16_rightRows.map Grid.ofRows
theorem box27686_0_gram16_right_eq : splitChild? row27686Orientation.signs box27686_0_gram16_run0 0 0 1 10 (108791239582945) true = box27686_0_gram16_right := by decide +kernel

theorem box27686_0_gram72_run : box27686_0_gram16_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram16_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram16_right

def box27686_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_right 0 0 3 7 (-39161985503971) false).map Grid.toRows)
def box27686_0_gram72_left : Option (Grid 12) := box27686_0_gram72_leftRows.map Grid.ofRows
theorem box27686_0_gram72_left_eq : splitChild? row27686Orientation.signs box27686_0_gram16_right 0 0 3 7 (-39161985503971) false = box27686_0_gram72_left := by decide +kernel

def box27686_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_right 0 0 3 7 (-39161985503971) true).map Grid.toRows)
def box27686_0_gram72_right : Option (Grid 12) := box27686_0_gram72_rightRows.map Grid.ofRows
theorem box27686_0_gram72_right_eq : splitChild? row27686Orientation.signs box27686_0_gram16_right 0 0 3 7 (-39161985503971) true = box27686_0_gram72_right := by decide +kernel

theorem box27686_0_gram82_run : box27686_0_gram72_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram72_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram72_right

def box27686_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram72_right 0 0 1 7 (-156381920337463) false).map Grid.toRows)
def box27686_0_gram82_left : Option (Grid 12) := box27686_0_gram82_leftRows.map Grid.ofRows
theorem box27686_0_gram82_left_eq : splitChild? row27686Orientation.signs box27686_0_gram72_right 0 0 1 7 (-156381920337463) false = box27686_0_gram82_left := by decide +kernel

def box27686_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram72_right 0 0 1 7 (-156381920337463) true).map Grid.toRows)
def box27686_0_gram82_right : Option (Grid 12) := box27686_0_gram82_rightRows.map Grid.ofRows
theorem box27686_0_gram82_right_eq : splitChild? row27686Orientation.signs box27686_0_gram72_right 0 0 1 7 (-156381920337463) true = box27686_0_gram82_right := by decide +kernel

theorem box27686_0_gram141_run : box27686_0_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram15_right

def box27686_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram15_right 0 0 1 10 (108791239582945) false).map Grid.toRows)
def box27686_0_gram141_left : Option (Grid 12) := box27686_0_gram141_leftRows.map Grid.ofRows
theorem box27686_0_gram141_left_eq : splitChild? row27686Orientation.signs box27686_0_gram15_right 0 0 1 10 (108791239582945) false = box27686_0_gram141_left := by decide +kernel

def box27686_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram15_right 0 0 1 10 (108791239582945) true).map Grid.toRows)
def box27686_0_gram141_right : Option (Grid 12) := box27686_0_gram141_rightRows.map Grid.ofRows
theorem box27686_0_gram141_right_eq : splitChild? row27686Orientation.signs box27686_0_gram15_right 0 0 1 10 (108791239582945) true = box27686_0_gram141_right := by decide +kernel

theorem box27686_0_gram173_run : box27686_0_gram141_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram141_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram141_right

def box27686_0_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram141_right 0 0 3 7 (-39161985503971) false).map Grid.toRows)
def box27686_0_gram173_left : Option (Grid 12) := box27686_0_gram173_leftRows.map Grid.ofRows
theorem box27686_0_gram173_left_eq : splitChild? row27686Orientation.signs box27686_0_gram141_right 0 0 3 7 (-39161985503971) false = box27686_0_gram173_left := by decide +kernel

def box27686_0_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram141_right 0 0 3 7 (-39161985503971) true).map Grid.toRows)
def box27686_0_gram173_right : Option (Grid 12) := box27686_0_gram173_rightRows.map Grid.ofRows
theorem box27686_0_gram173_right_eq : splitChild? row27686Orientation.signs box27686_0_gram141_right 0 0 3 7 (-39161985503971) true = box27686_0_gram173_right := by decide +kernel

def box27686_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram173_right.bind (run row27686Orientation.signs 4 0x2130327070327031))).map Grid.toRows)
def box27686_0_gram179_run0 : Option (Grid 12) := box27686_0_gram179_run0Rows.map Grid.ofRows
theorem box27686_0_gram179_run0_eq : (box27686_0_gram173_right.bind (run row27686Orientation.signs 4 0x2130327070327031)) = box27686_0_gram179_run0 := by decide +kernel

theorem box27686_0_gram179_run : box27686_0_gram173_right.bind (run row27686Orientation.signs 4 0x2130327070327031) = box27686_0_gram179_run0 :=
  box27686_0_gram179_run0_eq

def box27686_0_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram179_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
def box27686_0_gram179_left : Option (Grid 12) := box27686_0_gram179_leftRows.map Grid.ofRows
theorem box27686_0_gram179_left_eq : splitChild? row27686Orientation.signs box27686_0_gram179_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram179_left := by decide +kernel

def box27686_0_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram179_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
def box27686_0_gram179_right : Option (Grid 12) := box27686_0_gram179_rightRows.map Grid.ofRows
theorem box27686_0_gram179_right_eq : splitChild? row27686Orientation.signs box27686_0_gram179_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram179_right := by decide +kernel

theorem box27686_0_gram180_run : box27686_0_gram179_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram179_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram179_left

def box27686_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram179_left 0 0 1 10 (156381920337462) false).map Grid.toRows)
def box27686_0_gram180_left : Option (Grid 12) := box27686_0_gram180_leftRows.map Grid.ofRows
theorem box27686_0_gram180_left_eq : splitChild? row27686Orientation.signs box27686_0_gram179_left 0 0 1 10 (156381920337462) false = box27686_0_gram180_left := by decide +kernel

def box27686_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram179_left 0 0 1 10 (156381920337462) true).map Grid.toRows)
def box27686_0_gram180_right : Option (Grid 12) := box27686_0_gram180_rightRows.map Grid.ofRows
theorem box27686_0_gram180_right_eq : splitChild? row27686Orientation.signs box27686_0_gram179_left 0 0 1 10 (156381920337462) true = box27686_0_gram180_right := by decide +kernel

def box27686_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram180_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_0_gram181_run0 : Option (Grid 12) := box27686_0_gram181_run0Rows.map Grid.ofRows
theorem box27686_0_gram181_run0_eq : (box27686_0_gram180_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_0_gram181_run0 := by decide +kernel

theorem box27686_0_gram181_run : box27686_0_gram180_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_0_gram181_run0 :=
  box27686_0_gram181_run0_eq

def box27686_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram181_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
def box27686_0_gram181_left : Option (Grid 12) := box27686_0_gram181_leftRows.map Grid.ofRows
theorem box27686_0_gram181_left_eq : splitChild? row27686Orientation.signs box27686_0_gram181_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram181_left := by decide +kernel

def box27686_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram181_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
def box27686_0_gram181_right : Option (Grid 12) := box27686_0_gram181_rightRows.map Grid.ofRows
theorem box27686_0_gram181_right_eq : splitChild? row27686Orientation.signs box27686_0_gram181_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram181_right := by decide +kernel

def box27686_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram181_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_0_gram193_run0 : Option (Grid 12) := box27686_0_gram193_run0Rows.map Grid.ofRows
theorem box27686_0_gram193_run0_eq : (box27686_0_gram181_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_0_gram193_run0 := by decide +kernel

theorem box27686_0_gram193_run : box27686_0_gram181_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_0_gram193_run0 :=
  box27686_0_gram193_run0_eq

def box27686_0_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram193_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
def box27686_0_gram193_left : Option (Grid 12) := box27686_0_gram193_leftRows.map Grid.ofRows
theorem box27686_0_gram193_left_eq : splitChild? row27686Orientation.signs box27686_0_gram193_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram193_left := by decide +kernel

def box27686_0_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram193_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
def box27686_0_gram193_right : Option (Grid 12) := box27686_0_gram193_rightRows.map Grid.ofRows
theorem box27686_0_gram193_right_eq : splitChild? row27686Orientation.signs box27686_0_gram193_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram193_right := by decide +kernel

def box27686_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram180_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_0_gram216_run0 : Option (Grid 12) := box27686_0_gram216_run0Rows.map Grid.ofRows
theorem box27686_0_gram216_run0_eq : (box27686_0_gram180_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_0_gram216_run0 := by decide +kernel

theorem box27686_0_gram216_run : box27686_0_gram180_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_0_gram216_run0 :=
  box27686_0_gram216_run0_eq

def box27686_0_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram216_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
def box27686_0_gram216_left : Option (Grid 12) := box27686_0_gram216_leftRows.map Grid.ofRows
theorem box27686_0_gram216_left_eq : splitChild? row27686Orientation.signs box27686_0_gram216_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram216_left := by decide +kernel

def box27686_0_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram216_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
def box27686_0_gram216_right : Option (Grid 12) := box27686_0_gram216_rightRows.map Grid.ofRows
theorem box27686_0_gram216_right_eq : splitChild? row27686Orientation.signs box27686_0_gram216_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram216_right := by decide +kernel

theorem box27686_0_gram238_run : box27686_0_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram0_right

def box27686_0_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_right 0 0 3 7 (106718766453599) false).map Grid.toRows)
def box27686_0_gram238_left : Option (Grid 12) := box27686_0_gram238_leftRows.map Grid.ofRows
theorem box27686_0_gram238_left_eq : splitChild? row27686Orientation.signs box27686_0_gram0_right 0 0 3 7 (106718766453599) false = box27686_0_gram238_left := by decide +kernel

def box27686_0_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram0_right 0 0 3 7 (106718766453599) true).map Grid.toRows)
def box27686_0_gram238_right : Option (Grid 12) := box27686_0_gram238_rightRows.map Grid.ofRows
theorem box27686_0_gram238_right_eq : splitChild? row27686Orientation.signs box27686_0_gram0_right 0 0 3 7 (106718766453599) true = box27686_0_gram238_right := by decide +kernel

theorem box27686_0_gram239_run : box27686_0_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram238_left

def box27686_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram238_left 0 0 1 7 (-108791239582945) false).map Grid.toRows)
def box27686_0_gram239_left : Option (Grid 12) := box27686_0_gram239_leftRows.map Grid.ofRows
theorem box27686_0_gram239_left_eq : splitChild? row27686Orientation.signs box27686_0_gram238_left 0 0 1 7 (-108791239582945) false = box27686_0_gram239_left := by decide +kernel

def box27686_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram238_left 0 0 1 7 (-108791239582945) true).map Grid.toRows)
def box27686_0_gram239_right : Option (Grid 12) := box27686_0_gram239_rightRows.map Grid.ofRows
theorem box27686_0_gram239_right_eq : splitChild? row27686Orientation.signs box27686_0_gram238_left 0 0 1 7 (-108791239582945) true = box27686_0_gram239_right := by decide +kernel

def box27686_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram239_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
def box27686_0_gram240_run0 : Option (Grid 12) := box27686_0_gram240_run0Rows.map Grid.ofRows
theorem box27686_0_gram240_run0_eq : (box27686_0_gram239_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_0_gram240_run0 := by decide +kernel

theorem box27686_0_gram240_run : box27686_0_gram239_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_0_gram240_run0 :=
  box27686_0_gram240_run0_eq

def box27686_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_run0 0 0 1 10 (108791239582945) false).map Grid.toRows)
def box27686_0_gram240_left : Option (Grid 12) := box27686_0_gram240_leftRows.map Grid.ofRows
theorem box27686_0_gram240_left_eq : splitChild? row27686Orientation.signs box27686_0_gram240_run0 0 0 1 10 (108791239582945) false = box27686_0_gram240_left := by decide +kernel

def box27686_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_run0 0 0 1 10 (108791239582945) true).map Grid.toRows)
def box27686_0_gram240_right : Option (Grid 12) := box27686_0_gram240_rightRows.map Grid.ofRows
theorem box27686_0_gram240_right_eq : splitChild? row27686Orientation.signs box27686_0_gram240_run0 0 0 1 10 (108791239582945) true = box27686_0_gram240_right := by decide +kernel

theorem box27686_0_gram319_run : box27686_0_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram239_right

def box27686_0_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram239_right 0 0 1 10 (108791239582945) false).map Grid.toRows)
def box27686_0_gram319_left : Option (Grid 12) := box27686_0_gram319_leftRows.map Grid.ofRows
theorem box27686_0_gram319_left_eq : splitChild? row27686Orientation.signs box27686_0_gram239_right 0 0 1 10 (108791239582945) false = box27686_0_gram319_left := by decide +kernel

def box27686_0_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram239_right 0 0 1 10 (108791239582945) true).map Grid.toRows)
def box27686_0_gram319_right : Option (Grid 12) := box27686_0_gram319_rightRows.map Grid.ofRows
theorem box27686_0_gram319_right_eq : splitChild? row27686Orientation.signs box27686_0_gram239_right 0 0 1 10 (108791239582945) true = box27686_0_gram319_right := by decide +kernel

theorem box27686_0_gram320_run : box27686_0_gram319_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram319_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram319_left

def box27686_0_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram319_left 0 0 3 7 (58091849134409) false).map Grid.toRows)
def box27686_0_gram320_left : Option (Grid 12) := box27686_0_gram320_leftRows.map Grid.ofRows
theorem box27686_0_gram320_left_eq : splitChild? row27686Orientation.signs box27686_0_gram319_left 0 0 3 7 (58091849134409) false = box27686_0_gram320_left := by decide +kernel

def box27686_0_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram319_left 0 0 3 7 (58091849134409) true).map Grid.toRows)
def box27686_0_gram320_right : Option (Grid 12) := box27686_0_gram320_rightRows.map Grid.ofRows
theorem box27686_0_gram320_right_eq : splitChild? row27686Orientation.signs box27686_0_gram319_left 0 0 3 7 (58091849134409) true = box27686_0_gram320_right := by decide +kernel

def box27686_0_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram320_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_0_gram321_run0 : Option (Grid 12) := box27686_0_gram321_run0Rows.map Grid.ofRows
theorem box27686_0_gram321_run0_eq : (box27686_0_gram320_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_0_gram321_run0 := by decide +kernel

theorem box27686_0_gram321_run : box27686_0_gram320_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_0_gram321_run0 :=
  box27686_0_gram321_run0_eq

def box27686_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram321_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
def box27686_0_gram321_left : Option (Grid 12) := box27686_0_gram321_leftRows.map Grid.ofRows
theorem box27686_0_gram321_left_eq : splitChild? row27686Orientation.signs box27686_0_gram321_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram321_left := by decide +kernel

def box27686_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram321_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
def box27686_0_gram321_right : Option (Grid 12) := box27686_0_gram321_rightRows.map Grid.ofRows
theorem box27686_0_gram321_right_eq : splitChild? row27686Orientation.signs box27686_0_gram321_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram321_right := by decide +kernel

theorem box27686_0_gram370_run : box27686_0_gram320_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram320_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram320_right

def box27686_0_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram320_right 0 0 1 7 (-61200558828428) false).map Grid.toRows)
def box27686_0_gram370_left : Option (Grid 12) := box27686_0_gram370_leftRows.map Grid.ofRows
theorem box27686_0_gram370_left_eq : splitChild? row27686Orientation.signs box27686_0_gram320_right 0 0 1 7 (-61200558828428) false = box27686_0_gram370_left := by decide +kernel

def box27686_0_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram320_right 0 0 1 7 (-61200558828428) true).map Grid.toRows)
def box27686_0_gram370_right : Option (Grid 12) := box27686_0_gram370_rightRows.map Grid.ofRows
theorem box27686_0_gram370_right_eq : splitChild? row27686Orientation.signs box27686_0_gram320_right 0 0 1 7 (-61200558828428) true = box27686_0_gram370_right := by decide +kernel

theorem box27686_0_gram398_run : box27686_0_gram370_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram370_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram370_right

def box27686_0_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram370_right 0 0 1 10 (61200558828427) false).map Grid.toRows)
def box27686_0_gram398_left : Option (Grid 12) := box27686_0_gram398_leftRows.map Grid.ofRows
theorem box27686_0_gram398_left_eq : splitChild? row27686Orientation.signs box27686_0_gram370_right 0 0 1 10 (61200558828427) false = box27686_0_gram398_left := by decide +kernel

def box27686_0_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram370_right 0 0 1 10 (61200558828427) true).map Grid.toRows)
def box27686_0_gram398_right : Option (Grid 12) := box27686_0_gram398_rightRows.map Grid.ofRows
theorem box27686_0_gram398_right_eq : splitChild? row27686Orientation.signs box27686_0_gram370_right 0 0 1 10 (61200558828427) true = box27686_0_gram398_right := by decide +kernel

theorem box27686_0_gram432_run : box27686_0_gram398_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram398_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram398_right

def box27686_0_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram398_right 0 0 3 7 (82405307794004) false).map Grid.toRows)
def box27686_0_gram432_left : Option (Grid 12) := box27686_0_gram432_leftRows.map Grid.ofRows
theorem box27686_0_gram432_left_eq : splitChild? row27686Orientation.signs box27686_0_gram398_right 0 0 3 7 (82405307794004) false = box27686_0_gram432_left := by decide +kernel

def box27686_0_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram398_right 0 0 3 7 (82405307794004) true).map Grid.toRows)
def box27686_0_gram432_right : Option (Grid 12) := box27686_0_gram432_rightRows.map Grid.ofRows
theorem box27686_0_gram432_right_eq : splitChild? row27686Orientation.signs box27686_0_gram398_right 0 0 3 7 (82405307794004) true = box27686_0_gram432_right := by decide +kernel

theorem box27686_0_gram448_run : box27686_0_gram432_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram432_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram432_right

def box27686_0_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram432_right 0 0 1 7 (-37405218451169) false).map Grid.toRows)
def box27686_0_gram448_left : Option (Grid 12) := box27686_0_gram448_leftRows.map Grid.ofRows
theorem box27686_0_gram448_left_eq : splitChild? row27686Orientation.signs box27686_0_gram432_right 0 0 1 7 (-37405218451169) false = box27686_0_gram448_left := by decide +kernel

def box27686_0_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram432_right 0 0 1 7 (-37405218451169) true).map Grid.toRows)
def box27686_0_gram448_right : Option (Grid 12) := box27686_0_gram448_rightRows.map Grid.ofRows
theorem box27686_0_gram448_right_eq : splitChild? row27686Orientation.signs box27686_0_gram432_right 0 0 1 7 (-37405218451169) true = box27686_0_gram448_right := by decide +kernel

theorem box27686_0_gram452_run : box27686_0_gram448_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram448_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram448_right

def box27686_0_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram448_right 0 0 1 10 (84995899205686) false).map Grid.toRows)
def box27686_0_gram452_left : Option (Grid 12) := box27686_0_gram452_leftRows.map Grid.ofRows
theorem box27686_0_gram452_left_eq : splitChild? row27686Orientation.signs box27686_0_gram448_right 0 0 1 10 (84995899205686) false = box27686_0_gram452_left := by decide +kernel

def box27686_0_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram448_right 0 0 1 10 (84995899205686) true).map Grid.toRows)
def box27686_0_gram452_right : Option (Grid 12) := box27686_0_gram452_rightRows.map Grid.ofRows
theorem box27686_0_gram452_right_eq : splitChild? row27686Orientation.signs box27686_0_gram448_right 0 0 1 10 (84995899205686) true = box27686_0_gram452_right := by decide +kernel

def box27686_0_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram319_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
def box27686_0_gram483_run0 : Option (Grid 12) := box27686_0_gram483_run0Rows.map Grid.ofRows
theorem box27686_0_gram483_run0_eq : (box27686_0_gram319_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_0_gram483_run0 := by decide +kernel

theorem box27686_0_gram483_run : box27686_0_gram319_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_0_gram483_run0 :=
  box27686_0_gram483_run0_eq

def box27686_0_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram483_run0 0 0 3 7 (58091849134409) false).map Grid.toRows)
def box27686_0_gram483_left : Option (Grid 12) := box27686_0_gram483_leftRows.map Grid.ofRows
theorem box27686_0_gram483_left_eq : splitChild? row27686Orientation.signs box27686_0_gram483_run0 0 0 3 7 (58091849134409) false = box27686_0_gram483_left := by decide +kernel

def box27686_0_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram483_run0 0 0 3 7 (58091849134409) true).map Grid.toRows)
def box27686_0_gram483_right : Option (Grid 12) := box27686_0_gram483_rightRows.map Grid.ofRows
theorem box27686_0_gram483_right_eq : splitChild? row27686Orientation.signs box27686_0_gram483_run0 0 0 3 7 (58091849134409) true = box27686_0_gram483_right := by decide +kernel

def box27686_0_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram483_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_0_gram484_run0 : Option (Grid 12) := box27686_0_gram484_run0Rows.map Grid.ofRows
theorem box27686_0_gram484_run0_eq : (box27686_0_gram483_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_0_gram484_run0 := by decide +kernel

theorem box27686_0_gram484_run : box27686_0_gram483_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_0_gram484_run0 :=
  box27686_0_gram484_run0_eq

def box27686_0_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram484_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
def box27686_0_gram484_left : Option (Grid 12) := box27686_0_gram484_leftRows.map Grid.ofRows
theorem box27686_0_gram484_left_eq : splitChild? row27686Orientation.signs box27686_0_gram484_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram484_left := by decide +kernel

def box27686_0_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram484_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
def box27686_0_gram484_right : Option (Grid 12) := box27686_0_gram484_rightRows.map Grid.ofRows
theorem box27686_0_gram484_right_eq : splitChild? row27686Orientation.signs box27686_0_gram484_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram484_right := by decide +kernel

theorem box27686_0_gram485_run : box27686_0_gram484_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram484_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram484_left

def box27686_0_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram484_left 0 0 1 10 (156381920337462) false).map Grid.toRows)
def box27686_0_gram485_left : Option (Grid 12) := box27686_0_gram485_leftRows.map Grid.ofRows
theorem box27686_0_gram485_left_eq : splitChild? row27686Orientation.signs box27686_0_gram484_left 0 0 1 10 (156381920337462) false = box27686_0_gram485_left := by decide +kernel

def box27686_0_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram484_left 0 0 1 10 (156381920337462) true).map Grid.toRows)
def box27686_0_gram485_right : Option (Grid 12) := box27686_0_gram485_rightRows.map Grid.ofRows
theorem box27686_0_gram485_right_eq : splitChild? row27686Orientation.signs box27686_0_gram484_left 0 0 1 10 (156381920337462) true = box27686_0_gram485_right := by decide +kernel

def box27686_0_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram485_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_0_gram486_run0 : Option (Grid 12) := box27686_0_gram486_run0Rows.map Grid.ofRows
theorem box27686_0_gram486_run0_eq : (box27686_0_gram485_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_0_gram486_run0 := by decide +kernel

theorem box27686_0_gram486_run : box27686_0_gram485_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_0_gram486_run0 :=
  box27686_0_gram486_run0_eq

def box27686_0_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram486_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
def box27686_0_gram486_left : Option (Grid 12) := box27686_0_gram486_leftRows.map Grid.ofRows
theorem box27686_0_gram486_left_eq : splitChild? row27686Orientation.signs box27686_0_gram486_run0 0 0 3 7 (33778390474814) false = box27686_0_gram486_left := by decide +kernel

def box27686_0_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram486_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
def box27686_0_gram486_right : Option (Grid 12) := box27686_0_gram486_rightRows.map Grid.ofRows
theorem box27686_0_gram486_right_eq : splitChild? row27686Orientation.signs box27686_0_gram486_run0 0 0 3 7 (33778390474814) true = box27686_0_gram486_right := by decide +kernel

def box27686_0_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram486_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_0_gram487_run0 : Option (Grid 12) := box27686_0_gram487_run0Rows.map Grid.ofRows
theorem box27686_0_gram487_run0_eq : (box27686_0_gram486_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_0_gram487_run0 := by decide +kernel

theorem box27686_0_gram487_run : box27686_0_gram486_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_0_gram487_run0 :=
  box27686_0_gram487_run0_eq

def box27686_0_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram487_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
def box27686_0_gram487_left : Option (Grid 12) := box27686_0_gram487_leftRows.map Grid.ofRows
theorem box27686_0_gram487_left_eq : splitChild? row27686Orientation.signs box27686_0_gram487_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram487_left := by decide +kernel

def box27686_0_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram487_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
def box27686_0_gram487_right : Option (Grid 12) := box27686_0_gram487_rightRows.map Grid.ofRows
theorem box27686_0_gram487_right_eq : splitChild? row27686Orientation.signs box27686_0_gram487_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram487_right := by decide +kernel

def box27686_0_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram485_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
def box27686_0_gram539_run0 : Option (Grid 12) := box27686_0_gram539_run0Rows.map Grid.ofRows
theorem box27686_0_gram539_run0_eq : (box27686_0_gram485_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_0_gram539_run0 := by decide +kernel

theorem box27686_0_gram539_run : box27686_0_gram485_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_0_gram539_run0 :=
  box27686_0_gram539_run0_eq

def box27686_0_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram539_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
def box27686_0_gram539_left : Option (Grid 12) := box27686_0_gram539_leftRows.map Grid.ofRows
theorem box27686_0_gram539_left_eq : splitChild? row27686Orientation.signs box27686_0_gram539_run0 0 0 3 7 (33778390474814) false = box27686_0_gram539_left := by decide +kernel

def box27686_0_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram539_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
def box27686_0_gram539_right : Option (Grid 12) := box27686_0_gram539_rightRows.map Grid.ofRows
theorem box27686_0_gram539_right_eq : splitChild? row27686Orientation.signs box27686_0_gram539_run0 0 0 3 7 (33778390474814) true = box27686_0_gram539_right := by decide +kernel

def box27686_0_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram539_left.bind (run row27686Orientation.signs 2 0xa2737031))).map Grid.toRows)
def box27686_0_gram540_run0 : Option (Grid 12) := box27686_0_gram540_run0Rows.map Grid.ofRows
theorem box27686_0_gram540_run0_eq : (box27686_0_gram539_left.bind (run row27686Orientation.signs 2 0xa2737031)) = box27686_0_gram540_run0 := by decide +kernel

theorem box27686_0_gram540_run : box27686_0_gram539_left.bind (run row27686Orientation.signs 2 0xa2737031) = box27686_0_gram540_run0 :=
  box27686_0_gram540_run0_eq

def box27686_0_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram540_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
def box27686_0_gram540_left : Option (Grid 12) := box27686_0_gram540_leftRows.map Grid.ofRows
theorem box27686_0_gram540_left_eq : splitChild? row27686Orientation.signs box27686_0_gram540_run0 0 0 1 10 (180177260714721) false = box27686_0_gram540_left := by decide +kernel

def box27686_0_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram540_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
def box27686_0_gram540_right : Option (Grid 12) := box27686_0_gram540_rightRows.map Grid.ofRows
theorem box27686_0_gram540_right_eq : splitChild? row27686Orientation.signs box27686_0_gram540_run0 0 0 1 10 (180177260714721) true = box27686_0_gram540_right := by decide +kernel

def box27686_0_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram539_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
def box27686_0_gram559_run0 : Option (Grid 12) := box27686_0_gram559_run0Rows.map Grid.ofRows
theorem box27686_0_gram559_run0_eq : (box27686_0_gram539_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_0_gram559_run0 := by decide +kernel

theorem box27686_0_gram559_run : box27686_0_gram539_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_0_gram559_run0 :=
  box27686_0_gram559_run0_eq

def box27686_0_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram559_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
def box27686_0_gram559_left : Option (Grid 12) := box27686_0_gram559_leftRows.map Grid.ofRows
theorem box27686_0_gram559_left_eq : splitChild? row27686Orientation.signs box27686_0_gram559_run0 0 0 1 10 (180177260714721) false = box27686_0_gram559_left := by decide +kernel

def box27686_0_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram559_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
def box27686_0_gram559_right : Option (Grid 12) := box27686_0_gram559_rightRows.map Grid.ofRows
theorem box27686_0_gram559_right_eq : splitChild? row27686Orientation.signs box27686_0_gram559_run0 0 0 1 10 (180177260714721) true = box27686_0_gram559_right := by decide +kernel

def box27686_0_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram484_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_0_gram574_run0 : Option (Grid 12) := box27686_0_gram574_run0Rows.map Grid.ofRows
theorem box27686_0_gram574_run0_eq : (box27686_0_gram484_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram574_run0 := by decide +kernel

theorem box27686_0_gram574_run : box27686_0_gram484_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram574_run0 :=
  box27686_0_gram574_run0_eq

def box27686_0_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram574_run0 0 0 1 10 (156381920337462) false).map Grid.toRows)
def box27686_0_gram574_left : Option (Grid 12) := box27686_0_gram574_leftRows.map Grid.ofRows
theorem box27686_0_gram574_left_eq : splitChild? row27686Orientation.signs box27686_0_gram574_run0 0 0 1 10 (156381920337462) false = box27686_0_gram574_left := by decide +kernel

def box27686_0_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram574_run0 0 0 1 10 (156381920337462) true).map Grid.toRows)
def box27686_0_gram574_right : Option (Grid 12) := box27686_0_gram574_rightRows.map Grid.ofRows
theorem box27686_0_gram574_right_eq : splitChild? row27686Orientation.signs box27686_0_gram574_run0 0 0 1 10 (156381920337462) true = box27686_0_gram574_right := by decide +kernel

theorem box27686_0_gram575_run : box27686_0_gram574_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram574_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram574_left

def box27686_0_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram574_left 0 0 3 7 (33778390474814) false).map Grid.toRows)
def box27686_0_gram575_left : Option (Grid 12) := box27686_0_gram575_leftRows.map Grid.ofRows
theorem box27686_0_gram575_left_eq : splitChild? row27686Orientation.signs box27686_0_gram574_left 0 0 3 7 (33778390474814) false = box27686_0_gram575_left := by decide +kernel

def box27686_0_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram574_left 0 0 3 7 (33778390474814) true).map Grid.toRows)
def box27686_0_gram575_right : Option (Grid 12) := box27686_0_gram575_rightRows.map Grid.ofRows
theorem box27686_0_gram575_right_eq : splitChild? row27686Orientation.signs box27686_0_gram574_left 0 0 3 7 (33778390474814) true = box27686_0_gram575_right := by decide +kernel

theorem box27686_0_gram611_run : box27686_0_gram483_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram483_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram483_right

def box27686_0_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram483_right 0 0 1 7 (-61200558828428) false).map Grid.toRows)
def box27686_0_gram611_left : Option (Grid 12) := box27686_0_gram611_leftRows.map Grid.ofRows
theorem box27686_0_gram611_left_eq : splitChild? row27686Orientation.signs box27686_0_gram483_right 0 0 1 7 (-61200558828428) false = box27686_0_gram611_left := by decide +kernel

def box27686_0_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram483_right 0 0 1 7 (-61200558828428) true).map Grid.toRows)
def box27686_0_gram611_right : Option (Grid 12) := box27686_0_gram611_rightRows.map Grid.ofRows
theorem box27686_0_gram611_right_eq : splitChild? row27686Orientation.signs box27686_0_gram483_right 0 0 1 7 (-61200558828428) true = box27686_0_gram611_right := by decide +kernel

theorem box27686_0_gram612_run : box27686_0_gram611_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram611_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram611_left

def box27686_0_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram611_left 0 0 1 10 (156381920337462) false).map Grid.toRows)
def box27686_0_gram612_left : Option (Grid 12) := box27686_0_gram612_leftRows.map Grid.ofRows
theorem box27686_0_gram612_left_eq : splitChild? row27686Orientation.signs box27686_0_gram611_left 0 0 1 10 (156381920337462) false = box27686_0_gram612_left := by decide +kernel

def box27686_0_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram611_left 0 0 1 10 (156381920337462) true).map Grid.toRows)
def box27686_0_gram612_right : Option (Grid 12) := box27686_0_gram612_rightRows.map Grid.ofRows
theorem box27686_0_gram612_right_eq : splitChild? row27686Orientation.signs box27686_0_gram611_left 0 0 1 10 (156381920337462) true = box27686_0_gram612_right := by decide +kernel

def box27686_0_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram612_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_0_gram613_run0 : Option (Grid 12) := box27686_0_gram613_run0Rows.map Grid.ofRows
theorem box27686_0_gram613_run0_eq : (box27686_0_gram612_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_0_gram613_run0 := by decide +kernel

theorem box27686_0_gram613_run : box27686_0_gram612_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_0_gram613_run0 :=
  box27686_0_gram613_run0_eq

def box27686_0_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram613_run0 0 0 3 7 (82405307794004) false).map Grid.toRows)
def box27686_0_gram613_left : Option (Grid 12) := box27686_0_gram613_leftRows.map Grid.ofRows
theorem box27686_0_gram613_left_eq : splitChild? row27686Orientation.signs box27686_0_gram613_run0 0 0 3 7 (82405307794004) false = box27686_0_gram613_left := by decide +kernel

def box27686_0_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram613_run0 0 0 3 7 (82405307794004) true).map Grid.toRows)
def box27686_0_gram613_right : Option (Grid 12) := box27686_0_gram613_rightRows.map Grid.ofRows
theorem box27686_0_gram613_right_eq : splitChild? row27686Orientation.signs box27686_0_gram613_run0 0 0 3 7 (82405307794004) true = box27686_0_gram613_right := by decide +kernel

theorem box27686_0_gram669_run : box27686_0_gram611_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram611_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram611_right

def box27686_0_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram611_right 0 0 1 10 (156381920337462) false).map Grid.toRows)
def box27686_0_gram669_left : Option (Grid 12) := box27686_0_gram669_leftRows.map Grid.ofRows
theorem box27686_0_gram669_left_eq : splitChild? row27686Orientation.signs box27686_0_gram611_right 0 0 1 10 (156381920337462) false = box27686_0_gram669_left := by decide +kernel

def box27686_0_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram611_right 0 0 1 10 (156381920337462) true).map Grid.toRows)
def box27686_0_gram669_right : Option (Grid 12) := box27686_0_gram669_rightRows.map Grid.ofRows
theorem box27686_0_gram669_right_eq : splitChild? row27686Orientation.signs box27686_0_gram611_right 0 0 1 10 (156381920337462) true = box27686_0_gram669_right := by decide +kernel

def box27686_0_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram669_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_0_gram670_run0 : Option (Grid 12) := box27686_0_gram670_run0Rows.map Grid.ofRows
theorem box27686_0_gram670_run0_eq : (box27686_0_gram669_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_0_gram670_run0 := by decide +kernel

theorem box27686_0_gram670_run : box27686_0_gram669_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_0_gram670_run0 :=
  box27686_0_gram670_run0_eq

def box27686_0_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram670_run0 0 0 3 7 (82405307794004) false).map Grid.toRows)
def box27686_0_gram670_left : Option (Grid 12) := box27686_0_gram670_leftRows.map Grid.ofRows
theorem box27686_0_gram670_left_eq : splitChild? row27686Orientation.signs box27686_0_gram670_run0 0 0 3 7 (82405307794004) false = box27686_0_gram670_left := by decide +kernel

def box27686_0_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram670_run0 0 0 3 7 (82405307794004) true).map Grid.toRows)
def box27686_0_gram670_right : Option (Grid 12) := box27686_0_gram670_rightRows.map Grid.ofRows
theorem box27686_0_gram670_right_eq : splitChild? row27686Orientation.signs box27686_0_gram670_run0 0 0 3 7 (82405307794004) true = box27686_0_gram670_right := by decide +kernel

def box27686_0_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram670_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_0_gram671_run0 : Option (Grid 12) := box27686_0_gram671_run0Rows.map Grid.ofRows
theorem box27686_0_gram671_run0_eq : (box27686_0_gram670_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram671_run0 := by decide +kernel

theorem box27686_0_gram671_run : box27686_0_gram670_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram671_run0 :=
  box27686_0_gram671_run0_eq

def box27686_0_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram671_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
def box27686_0_gram671_left : Option (Grid 12) := box27686_0_gram671_leftRows.map Grid.ofRows
theorem box27686_0_gram671_left_eq : splitChild? row27686Orientation.signs box27686_0_gram671_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram671_left := by decide +kernel

def box27686_0_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram671_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
def box27686_0_gram671_right : Option (Grid 12) := box27686_0_gram671_rightRows.map Grid.ofRows
theorem box27686_0_gram671_right_eq : splitChild? row27686Orientation.signs box27686_0_gram671_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram671_right := by decide +kernel

theorem box27686_0_gram732_run : box27686_0_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram238_right

def box27686_0_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram238_right 0 0 1 10 (108791239582945) false).map Grid.toRows)
def box27686_0_gram732_left : Option (Grid 12) := box27686_0_gram732_leftRows.map Grid.ofRows
theorem box27686_0_gram732_left_eq : splitChild? row27686Orientation.signs box27686_0_gram238_right 0 0 1 10 (108791239582945) false = box27686_0_gram732_left := by decide +kernel

def box27686_0_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram238_right 0 0 1 10 (108791239582945) true).map Grid.toRows)
def box27686_0_gram732_right : Option (Grid 12) := box27686_0_gram732_rightRows.map Grid.ofRows
theorem box27686_0_gram732_right_eq : splitChild? row27686Orientation.signs box27686_0_gram238_right 0 0 1 10 (108791239582945) true = box27686_0_gram732_right := by decide +kernel

theorem box27686_0_gram733_run : box27686_0_gram732_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram732_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram732_left

def box27686_0_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram732_left 0 0 1 7 (-91093771700485) false).map Grid.toRows)
def box27686_0_gram733_left : Option (Grid 12) := box27686_0_gram733_leftRows.map Grid.ofRows
theorem box27686_0_gram733_left_eq : splitChild? row27686Orientation.signs box27686_0_gram732_left 0 0 1 7 (-91093771700485) false = box27686_0_gram733_left := by decide +kernel

def box27686_0_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram732_left 0 0 1 7 (-91093771700485) true).map Grid.toRows)
def box27686_0_gram733_right : Option (Grid 12) := box27686_0_gram733_rightRows.map Grid.ofRows
theorem box27686_0_gram733_right_eq : splitChild? row27686Orientation.signs box27686_0_gram732_left 0 0 1 7 (-91093771700485) true = box27686_0_gram733_right := by decide +kernel

theorem box27686_0_gram735_run : box27686_0_gram733_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram733_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram733_right

def box27686_0_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram733_right 0 0 3 7 (155345683772789) false).map Grid.toRows)
def box27686_0_gram735_left : Option (Grid 12) := box27686_0_gram735_leftRows.map Grid.ofRows
theorem box27686_0_gram735_left_eq : splitChild? row27686Orientation.signs box27686_0_gram733_right 0 0 3 7 (155345683772789) false = box27686_0_gram735_left := by decide +kernel

def box27686_0_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram733_right 0 0 3 7 (155345683772789) true).map Grid.toRows)
def box27686_0_gram735_right : Option (Grid 12) := box27686_0_gram735_rightRows.map Grid.ofRows
theorem box27686_0_gram735_right_eq : splitChild? row27686Orientation.signs box27686_0_gram733_right 0 0 3 7 (155345683772789) true = box27686_0_gram735_right := by decide +kernel

theorem box27686_0_gram736_run : box27686_0_gram735_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram735_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram735_left

def box27686_0_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram735_left 0 0 1 10 (61200558828427) false).map Grid.toRows)
def box27686_0_gram736_left : Option (Grid 12) := box27686_0_gram736_leftRows.map Grid.ofRows
theorem box27686_0_gram736_left_eq : splitChild? row27686Orientation.signs box27686_0_gram735_left 0 0 1 10 (61200558828427) false = box27686_0_gram736_left := by decide +kernel

def box27686_0_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram735_left 0 0 1 10 (61200558828427) true).map Grid.toRows)
def box27686_0_gram736_right : Option (Grid 12) := box27686_0_gram736_rightRows.map Grid.ofRows
theorem box27686_0_gram736_right_eq : splitChild? row27686Orientation.signs box27686_0_gram735_left 0 0 1 10 (61200558828427) true = box27686_0_gram736_right := by decide +kernel

theorem box27686_0_gram746_run : box27686_0_gram736_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram736_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram736_right

def box27686_0_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram736_right 0 0 1 7 (-52351824887198) false).map Grid.toRows)
def box27686_0_gram746_left : Option (Grid 12) := box27686_0_gram746_leftRows.map Grid.ofRows
theorem box27686_0_gram746_left_eq : splitChild? row27686Orientation.signs box27686_0_gram736_right 0 0 1 7 (-52351824887198) false = box27686_0_gram746_left := by decide +kernel

def box27686_0_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram736_right 0 0 1 7 (-52351824887198) true).map Grid.toRows)
def box27686_0_gram746_right : Option (Grid 12) := box27686_0_gram746_rightRows.map Grid.ofRows
theorem box27686_0_gram746_right_eq : splitChild? row27686Orientation.signs box27686_0_gram736_right 0 0 1 7 (-52351824887198) true = box27686_0_gram746_right := by decide +kernel

def box27686_0_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram746_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_0_gram752_run0 : Option (Grid 12) := box27686_0_gram752_run0Rows.map Grid.ofRows
theorem box27686_0_gram752_run0_eq : (box27686_0_gram746_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_0_gram752_run0 := by decide +kernel

theorem box27686_0_gram752_run : box27686_0_gram746_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_0_gram752_run0 :=
  box27686_0_gram752_run0_eq

def box27686_0_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram752_run0 0 0 3 7 (131032225113194) false).map Grid.toRows)
def box27686_0_gram752_left : Option (Grid 12) := box27686_0_gram752_leftRows.map Grid.ofRows
theorem box27686_0_gram752_left_eq : splitChild? row27686Orientation.signs box27686_0_gram752_run0 0 0 3 7 (131032225113194) false = box27686_0_gram752_left := by decide +kernel

def box27686_0_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram752_run0 0 0 3 7 (131032225113194) true).map Grid.toRows)
def box27686_0_gram752_right : Option (Grid 12) := box27686_0_gram752_rightRows.map Grid.ofRows
theorem box27686_0_gram752_right_eq : splitChild? row27686Orientation.signs box27686_0_gram752_run0 0 0 3 7 (131032225113194) true = box27686_0_gram752_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
