module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_25_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208405831975173, 208590549928640)))).map Grid.toRows)
def box27686_25_start : Option (Grid 12) := box27686_25_startRows.map Grid.ofRows
theorem box27686_25_start_eq : (some (angleStart row27686Pattern row27686Cuts (208405831975173, 208590549928640))) = box27686_25_start := by decide +kernel

def box27686_25_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_start.bind (run row27686Orientation.signs 2 0x43909140))).map Grid.toRows)
def box27686_25_gram0_run0 : Option (Grid 12) := box27686_25_gram0_run0Rows.map Grid.ofRows
theorem box27686_25_gram0_run0_eq : (box27686_25_start.bind (run row27686Orientation.signs 2 0x43909140)) = box27686_25_gram0_run0 := by decide +kernel

theorem box27686_25_gram0_run : box27686_25_start.bind (run row27686Orientation.signs 2 0x43909140) = box27686_25_gram0_run0 :=
  box27686_25_gram0_run0_eq

def box27686_25_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_run0 0 0 3 7 (19684409695659) false).map Grid.toRows)
def box27686_25_gram0_left : Option (Grid 12) := box27686_25_gram0_leftRows.map Grid.ofRows
theorem box27686_25_gram0_left_eq : splitChild? row27686Orientation.signs box27686_25_gram0_run0 0 0 3 7 (19684409695659) false = box27686_25_gram0_left := by decide +kernel

def box27686_25_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_run0 0 0 3 7 (19684409695659) true).map Grid.toRows)
def box27686_25_gram0_right : Option (Grid 12) := box27686_25_gram0_rightRows.map Grid.ofRows
theorem box27686_25_gram0_right_eq : splitChild? row27686Orientation.signs box27686_25_gram0_run0 0 0 3 7 (19684409695659) true = box27686_25_gram0_right := by decide +kernel

theorem box27686_25_gram1_run : box27686_25_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram0_left

def box27686_25_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_left 0 0 3 7 (-74768660420831) false).map Grid.toRows)
def box27686_25_gram1_left : Option (Grid 12) := box27686_25_gram1_leftRows.map Grid.ofRows
theorem box27686_25_gram1_left_eq : splitChild? row27686Orientation.signs box27686_25_gram0_left 0 0 3 7 (-74768660420831) false = box27686_25_gram1_left := by decide +kernel

def box27686_25_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_left 0 0 3 7 (-74768660420831) true).map Grid.toRows)
def box27686_25_gram1_right : Option (Grid 12) := box27686_25_gram1_rightRows.map Grid.ofRows
theorem box27686_25_gram1_right_eq : splitChild? row27686Orientation.signs box27686_25_gram0_left 0 0 3 7 (-74768660420831) true = box27686_25_gram1_right := by decide +kernel

theorem box27686_25_gram31_run : box27686_25_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1_right

def box27686_25_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1_right 0 0 1 7 (-117862767139859) false).map Grid.toRows)
def box27686_25_gram31_left : Option (Grid 12) := box27686_25_gram31_leftRows.map Grid.ofRows
theorem box27686_25_gram31_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1_right 0 0 1 7 (-117862767139859) false = box27686_25_gram31_left := by decide +kernel

def box27686_25_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1_right 0 0 1 7 (-117862767139859) true).map Grid.toRows)
def box27686_25_gram31_right : Option (Grid 12) := box27686_25_gram31_rightRows.map Grid.ofRows
theorem box27686_25_gram31_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1_right 0 0 1 7 (-117862767139859) true = box27686_25_gram31_right := by decide +kernel

theorem box27686_25_gram32_run : box27686_25_gram31_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram31_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram31_left

def box27686_25_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram31_left 0 0 1 10 (117862767139859) false).map Grid.toRows)
def box27686_25_gram32_left : Option (Grid 12) := box27686_25_gram32_leftRows.map Grid.ofRows
theorem box27686_25_gram32_left_eq : splitChild? row27686Orientation.signs box27686_25_gram31_left 0 0 1 10 (117862767139859) false = box27686_25_gram32_left := by decide +kernel

def box27686_25_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram31_left 0 0 1 10 (117862767139859) true).map Grid.toRows)
def box27686_25_gram32_right : Option (Grid 12) := box27686_25_gram32_rightRows.map Grid.ofRows
theorem box27686_25_gram32_right_eq : splitChild? row27686Orientation.signs box27686_25_gram31_left 0 0 1 10 (117862767139859) true = box27686_25_gram32_right := by decide +kernel

theorem box27686_25_gram118_run : box27686_25_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram32_right

def box27686_25_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram32_right 0 0 3 7 (-27542125362586) false).map Grid.toRows)
def box27686_25_gram118_left : Option (Grid 12) := box27686_25_gram118_leftRows.map Grid.ofRows
theorem box27686_25_gram118_left_eq : splitChild? row27686Orientation.signs box27686_25_gram32_right 0 0 3 7 (-27542125362586) false = box27686_25_gram118_left := by decide +kernel

def box27686_25_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram32_right 0 0 3 7 (-27542125362586) true).map Grid.toRows)
def box27686_25_gram118_right : Option (Grid 12) := box27686_25_gram118_rightRows.map Grid.ofRows
theorem box27686_25_gram118_right_eq : splitChild? row27686Orientation.signs box27686_25_gram32_right 0 0 3 7 (-27542125362586) true = box27686_25_gram118_right := by decide +kernel

theorem box27686_25_gram164_run : box27686_25_gram118_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram118_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram118_right

def box27686_25_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram118_right 0 0 1 10 (163226658534249) false).map Grid.toRows)
def box27686_25_gram164_left : Option (Grid 12) := box27686_25_gram164_leftRows.map Grid.ofRows
theorem box27686_25_gram164_left_eq : splitChild? row27686Orientation.signs box27686_25_gram118_right 0 0 1 10 (163226658534249) false = box27686_25_gram164_left := by decide +kernel

def box27686_25_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram118_right 0 0 1 10 (163226658534249) true).map Grid.toRows)
def box27686_25_gram164_right : Option (Grid 12) := box27686_25_gram164_rightRows.map Grid.ofRows
theorem box27686_25_gram164_right_eq : splitChild? row27686Orientation.signs box27686_25_gram118_right 0 0 1 10 (163226658534249) true = box27686_25_gram164_right := by decide +kernel

theorem box27686_25_gram165_run : box27686_25_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram164_left

def box27686_25_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram164_left 0 0 1 7 (-161237282399499) false).map Grid.toRows)
def box27686_25_gram165_left : Option (Grid 12) := box27686_25_gram165_leftRows.map Grid.ofRows
theorem box27686_25_gram165_left_eq : splitChild? row27686Orientation.signs box27686_25_gram164_left 0 0 1 7 (-161237282399499) false = box27686_25_gram165_left := by decide +kernel

def box27686_25_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram164_left 0 0 1 7 (-161237282399499) true).map Grid.toRows)
def box27686_25_gram165_right : Option (Grid 12) := box27686_25_gram165_rightRows.map Grid.ofRows
theorem box27686_25_gram165_right_eq : splitChild? row27686Orientation.signs box27686_25_gram164_left 0 0 1 7 (-161237282399499) true = box27686_25_gram165_right := by decide +kernel

def box27686_25_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram165_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram167_run0 : Option (Grid 12) := box27686_25_gram167_run0Rows.map Grid.ofRows
theorem box27686_25_gram167_run0_eq : (box27686_25_gram165_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram167_run0 := by decide +kernel

theorem box27686_25_gram167_run : box27686_25_gram165_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram167_run0 :=
  box27686_25_gram167_run0_eq

def box27686_25_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram167_run0 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram167_left : Option (Grid 12) := box27686_25_gram167_leftRows.map Grid.ofRows
theorem box27686_25_gram167_left_eq : splitChild? row27686Orientation.signs box27686_25_gram167_run0 0 0 3 7 (-3928857833464) false = box27686_25_gram167_left := by decide +kernel

def box27686_25_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram167_run0 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram167_right : Option (Grid 12) := box27686_25_gram167_rightRows.map Grid.ofRows
theorem box27686_25_gram167_right_eq : splitChild? row27686Orientation.signs box27686_25_gram167_run0 0 0 3 7 (-3928857833464) true = box27686_25_gram167_right := by decide +kernel

theorem box27686_25_gram168_run : box27686_25_gram167_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram167_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram167_left

def box27686_25_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram167_left 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram168_left : Option (Grid 12) := box27686_25_gram168_leftRows.map Grid.ofRows
theorem box27686_25_gram168_left_eq : splitChild? row27686Orientation.signs box27686_25_gram167_left 0 0 1 10 (140544712837054) false = box27686_25_gram168_left := by decide +kernel

def box27686_25_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram167_left 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram168_right : Option (Grid 12) := box27686_25_gram168_rightRows.map Grid.ofRows
theorem box27686_25_gram168_right_eq : splitChild? row27686Orientation.signs box27686_25_gram167_left 0 0 1 10 (140544712837054) true = box27686_25_gram168_right := by decide +kernel

theorem box27686_25_gram293_run : box27686_25_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram31_right

def box27686_25_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram31_right 0 0 1 10 (117862767139859) false).map Grid.toRows)
def box27686_25_gram293_left : Option (Grid 12) := box27686_25_gram293_leftRows.map Grid.ofRows
theorem box27686_25_gram293_left_eq : splitChild? row27686Orientation.signs box27686_25_gram31_right 0 0 1 10 (117862767139859) false = box27686_25_gram293_left := by decide +kernel

def box27686_25_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram31_right 0 0 1 10 (117862767139859) true).map Grid.toRows)
def box27686_25_gram293_right : Option (Grid 12) := box27686_25_gram293_rightRows.map Grid.ofRows
theorem box27686_25_gram293_right_eq : splitChild? row27686Orientation.signs box27686_25_gram31_right 0 0 1 10 (117862767139859) true = box27686_25_gram293_right := by decide +kernel

theorem box27686_25_gram294_run : box27686_25_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram293_left

def box27686_25_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram293_left 0 0 3 7 (-27542125362586) false).map Grid.toRows)
def box27686_25_gram294_left : Option (Grid 12) := box27686_25_gram294_leftRows.map Grid.ofRows
theorem box27686_25_gram294_left_eq : splitChild? row27686Orientation.signs box27686_25_gram293_left 0 0 3 7 (-27542125362586) false = box27686_25_gram294_left := by decide +kernel

def box27686_25_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram293_left 0 0 3 7 (-27542125362586) true).map Grid.toRows)
def box27686_25_gram294_right : Option (Grid 12) := box27686_25_gram294_rightRows.map Grid.ofRows
theorem box27686_25_gram294_right_eq : splitChild? row27686Orientation.signs box27686_25_gram293_left 0 0 3 7 (-27542125362586) true = box27686_25_gram294_right := by decide +kernel

theorem box27686_25_gram295_run : box27686_25_gram294_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram294_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram294_left

def box27686_25_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram294_left 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram295_left : Option (Grid 12) := box27686_25_gram295_leftRows.map Grid.ofRows
theorem box27686_25_gram295_left_eq : splitChild? row27686Orientation.signs box27686_25_gram294_left 0 0 1 7 (-72498875745469) false = box27686_25_gram295_left := by decide +kernel

def box27686_25_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram294_left 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram295_right : Option (Grid 12) := box27686_25_gram295_rightRows.map Grid.ofRows
theorem box27686_25_gram295_right_eq : splitChild? row27686Orientation.signs box27686_25_gram294_left 0 0 1 7 (-72498875745469) true = box27686_25_gram295_right := by decide +kernel

theorem box27686_25_gram344_run : box27686_25_gram294_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram294_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram294_right

def box27686_25_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram294_right 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram344_left : Option (Grid 12) := box27686_25_gram344_leftRows.map Grid.ofRows
theorem box27686_25_gram344_left_eq : splitChild? row27686Orientation.signs box27686_25_gram294_right 0 0 1 7 (-72498875745469) false = box27686_25_gram344_left := by decide +kernel

def box27686_25_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram294_right 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram344_right : Option (Grid 12) := box27686_25_gram344_rightRows.map Grid.ofRows
theorem box27686_25_gram344_right_eq : splitChild? row27686Orientation.signs box27686_25_gram294_right 0 0 1 7 (-72498875745469) true = box27686_25_gram344_right := by decide +kernel

theorem box27686_25_gram345_run : box27686_25_gram344_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram344_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram344_left

def box27686_25_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram344_left 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram345_left : Option (Grid 12) := box27686_25_gram345_leftRows.map Grid.ofRows
theorem box27686_25_gram345_left_eq : splitChild? row27686Orientation.signs box27686_25_gram344_left 0 0 1 10 (72498875745468) false = box27686_25_gram345_left := by decide +kernel

def box27686_25_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram344_left 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram345_right : Option (Grid 12) := box27686_25_gram345_rightRows.map Grid.ofRows
theorem box27686_25_gram345_right_eq : splitChild? row27686Orientation.signs box27686_25_gram344_left 0 0 1 10 (72498875745468) true = box27686_25_gram345_right := by decide +kernel

theorem box27686_25_gram363_run : box27686_25_gram345_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram345_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram345_right

def box27686_25_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram345_right 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram363_left : Option (Grid 12) := box27686_25_gram363_leftRows.map Grid.ofRows
theorem box27686_25_gram363_left_eq : splitChild? row27686Orientation.signs box27686_25_gram345_right 0 0 3 7 (-3928857833464) false = box27686_25_gram363_left := by decide +kernel

def box27686_25_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram345_right 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram363_right : Option (Grid 12) := box27686_25_gram363_rightRows.map Grid.ofRows
theorem box27686_25_gram363_right_eq : splitChild? row27686Orientation.signs box27686_25_gram345_right 0 0 3 7 (-3928857833464) true = box27686_25_gram363_right := by decide +kernel

theorem box27686_25_gram364_run : box27686_25_gram363_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram363_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram363_left

def box27686_25_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram363_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram364_left : Option (Grid 12) := box27686_25_gram364_leftRows.map Grid.ofRows
theorem box27686_25_gram364_left_eq : splitChild? row27686Orientation.signs box27686_25_gram363_left 0 0 1 10 (95180821442663) false = box27686_25_gram364_left := by decide +kernel

def box27686_25_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram363_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram364_right : Option (Grid 12) := box27686_25_gram364_rightRows.map Grid.ofRows
theorem box27686_25_gram364_right_eq : splitChild? row27686Orientation.signs box27686_25_gram363_left 0 0 1 10 (95180821442663) true = box27686_25_gram364_right := by decide +kernel

def box27686_25_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram344_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_25_gram416_run0 : Option (Grid 12) := box27686_25_gram416_run0Rows.map Grid.ofRows
theorem box27686_25_gram416_run0_eq : (box27686_25_gram344_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram416_run0 := by decide +kernel

theorem box27686_25_gram416_run : box27686_25_gram344_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram416_run0 :=
  box27686_25_gram416_run0_eq

def box27686_25_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_run0 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram416_left : Option (Grid 12) := box27686_25_gram416_leftRows.map Grid.ofRows
theorem box27686_25_gram416_left_eq : splitChild? row27686Orientation.signs box27686_25_gram416_run0 0 0 1 10 (72498875745468) false = box27686_25_gram416_left := by decide +kernel

def box27686_25_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_run0 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram416_right : Option (Grid 12) := box27686_25_gram416_rightRows.map Grid.ofRows
theorem box27686_25_gram416_right_eq : splitChild? row27686Orientation.signs box27686_25_gram416_run0 0 0 1 10 (72498875745468) true = box27686_25_gram416_right := by decide +kernel

theorem box27686_25_gram417_run : box27686_25_gram416_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram416_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram416_left

def box27686_25_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_left 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram417_left : Option (Grid 12) := box27686_25_gram417_leftRows.map Grid.ofRows
theorem box27686_25_gram417_left_eq : splitChild? row27686Orientation.signs box27686_25_gram416_left 0 0 3 7 (-3928857833464) false = box27686_25_gram417_left := by decide +kernel

def box27686_25_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_left 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram417_right : Option (Grid 12) := box27686_25_gram417_rightRows.map Grid.ofRows
theorem box27686_25_gram417_right_eq : splitChild? row27686Orientation.signs box27686_25_gram416_left 0 0 3 7 (-3928857833464) true = box27686_25_gram417_right := by decide +kernel

theorem box27686_25_gram438_run : box27686_25_gram416_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram416_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram416_right

def box27686_25_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_right 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram438_left : Option (Grid 12) := box27686_25_gram438_leftRows.map Grid.ofRows
theorem box27686_25_gram438_left_eq : splitChild? row27686Orientation.signs box27686_25_gram416_right 0 0 3 7 (-3928857833464) false = box27686_25_gram438_left := by decide +kernel

def box27686_25_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram416_right 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram438_right : Option (Grid 12) := box27686_25_gram438_rightRows.map Grid.ofRows
theorem box27686_25_gram438_right_eq : splitChild? row27686Orientation.signs box27686_25_gram416_right 0 0 3 7 (-3928857833464) true = box27686_25_gram438_right := by decide +kernel

def box27686_25_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram438_left.bind (run row27686Orientation.signs 12 0x21302173321087a3217332102173321021732130a3713270))).map Grid.toRows)
def box27686_25_gram439_run0 : Option (Grid 12) := box27686_25_gram439_run0Rows.map Grid.ofRows
theorem box27686_25_gram439_run0_eq : (box27686_25_gram438_left.bind (run row27686Orientation.signs 12 0x21302173321087a3217332102173321021732130a3713270)) = box27686_25_gram439_run0 := by decide +kernel

theorem box27686_25_gram439_run : box27686_25_gram438_left.bind (run row27686Orientation.signs 12 0x21302173321087a3217332102173321021732130a3713270) = box27686_25_gram439_run0 :=
  box27686_25_gram439_run0_eq

def box27686_25_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram439_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram439_left : Option (Grid 12) := box27686_25_gram439_leftRows.map Grid.ofRows
theorem box27686_25_gram439_left_eq : splitChild? row27686Orientation.signs box27686_25_gram439_run0 0 0 1 10 (95180821442663) false = box27686_25_gram439_left := by decide +kernel

def box27686_25_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram439_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram439_right : Option (Grid 12) := box27686_25_gram439_rightRows.map Grid.ofRows
theorem box27686_25_gram439_right_eq : splitChild? row27686Orientation.signs box27686_25_gram439_run0 0 0 1 10 (95180821442663) true = box27686_25_gram439_right := by decide +kernel

def box27686_25_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram438_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_25_gram458_run0 : Option (Grid 12) := box27686_25_gram458_run0Rows.map Grid.ofRows
theorem box27686_25_gram458_run0_eq : (box27686_25_gram438_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_25_gram458_run0 := by decide +kernel

theorem box27686_25_gram458_run : box27686_25_gram438_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_25_gram458_run0 :=
  box27686_25_gram458_run0_eq

def box27686_25_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram458_run0 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram458_left : Option (Grid 12) := box27686_25_gram458_leftRows.map Grid.ofRows
theorem box27686_25_gram458_left_eq : splitChild? row27686Orientation.signs box27686_25_gram458_run0 0 0 1 7 (-49816930048274) false = box27686_25_gram458_left := by decide +kernel

def box27686_25_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram458_run0 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram458_right : Option (Grid 12) := box27686_25_gram458_rightRows.map Grid.ofRows
theorem box27686_25_gram458_right_eq : splitChild? row27686Orientation.signs box27686_25_gram458_run0 0 0 1 7 (-49816930048274) true = box27686_25_gram458_right := by decide +kernel

def box27686_25_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram458_left.bind (run row27686Orientation.signs 6 0x321087a32173a37192302130))).map Grid.toRows)
def box27686_25_gram459_run0 : Option (Grid 12) := box27686_25_gram459_run0Rows.map Grid.ofRows
theorem box27686_25_gram459_run0_eq : (box27686_25_gram458_left.bind (run row27686Orientation.signs 6 0x321087a32173a37192302130)) = box27686_25_gram459_run0 := by decide +kernel

theorem box27686_25_gram459_run : box27686_25_gram458_left.bind (run row27686Orientation.signs 6 0x321087a32173a37192302130) = box27686_25_gram459_run0 :=
  box27686_25_gram459_run0_eq

def box27686_25_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram459_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram459_left : Option (Grid 12) := box27686_25_gram459_leftRows.map Grid.ofRows
theorem box27686_25_gram459_left_eq : splitChild? row27686Orientation.signs box27686_25_gram459_run0 0 0 1 10 (95180821442663) false = box27686_25_gram459_left := by decide +kernel

def box27686_25_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram459_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram459_right : Option (Grid 12) := box27686_25_gram459_rightRows.map Grid.ofRows
theorem box27686_25_gram459_right_eq : splitChild? row27686Orientation.signs box27686_25_gram459_run0 0 0 1 10 (95180821442663) true = box27686_25_gram459_right := by decide +kernel

theorem box27686_25_gram491_run : box27686_25_gram293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram293_right

def box27686_25_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram293_right 0 0 3 7 (-27542125362586) false).map Grid.toRows)
def box27686_25_gram491_left : Option (Grid 12) := box27686_25_gram491_leftRows.map Grid.ofRows
theorem box27686_25_gram491_left_eq : splitChild? row27686Orientation.signs box27686_25_gram293_right 0 0 3 7 (-27542125362586) false = box27686_25_gram491_left := by decide +kernel

def box27686_25_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram293_right 0 0 3 7 (-27542125362586) true).map Grid.toRows)
def box27686_25_gram491_right : Option (Grid 12) := box27686_25_gram491_rightRows.map Grid.ofRows
theorem box27686_25_gram491_right_eq : splitChild? row27686Orientation.signs box27686_25_gram293_right 0 0 3 7 (-27542125362586) true = box27686_25_gram491_right := by decide +kernel

def box27686_25_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram491_left.bind (run row27686Orientation.signs 3 0x75a3a173a371))).map Grid.toRows)
def box27686_25_gram492_run0 : Option (Grid 12) := box27686_25_gram492_run0Rows.map Grid.ofRows
theorem box27686_25_gram492_run0_eq : (box27686_25_gram491_left.bind (run row27686Orientation.signs 3 0x75a3a173a371)) = box27686_25_gram492_run0 := by decide +kernel

theorem box27686_25_gram492_run : box27686_25_gram491_left.bind (run row27686Orientation.signs 3 0x75a3a173a371) = box27686_25_gram492_run0 :=
  box27686_25_gram492_run0_eq

def box27686_25_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram492_run0 0 0 1 10 (158796900355235) false).map Grid.toRows)
def box27686_25_gram492_left : Option (Grid 12) := box27686_25_gram492_leftRows.map Grid.ofRows
theorem box27686_25_gram492_left_eq : splitChild? row27686Orientation.signs box27686_25_gram492_run0 0 0 1 10 (158796900355235) false = box27686_25_gram492_left := by decide +kernel

def box27686_25_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram492_run0 0 0 1 10 (158796900355235) true).map Grid.toRows)
def box27686_25_gram492_right : Option (Grid 12) := box27686_25_gram492_rightRows.map Grid.ofRows
theorem box27686_25_gram492_right_eq : splitChild? row27686Orientation.signs box27686_25_gram492_run0 0 0 1 10 (158796900355235) true = box27686_25_gram492_right := by decide +kernel

theorem box27686_25_gram493_run : box27686_25_gram492_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram492_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram492_left

def box27686_25_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram492_left 0 0 1 7 (-79459919534948) false).map Grid.toRows)
def box27686_25_gram493_left : Option (Grid 12) := box27686_25_gram493_leftRows.map Grid.ofRows
theorem box27686_25_gram493_left_eq : splitChild? row27686Orientation.signs box27686_25_gram492_left 0 0 1 7 (-79459919534948) false = box27686_25_gram493_left := by decide +kernel

def box27686_25_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram492_left 0 0 1 7 (-79459919534948) true).map Grid.toRows)
def box27686_25_gram493_right : Option (Grid 12) := box27686_25_gram493_rightRows.map Grid.ofRows
theorem box27686_25_gram493_right_eq : splitChild? row27686Orientation.signs box27686_25_gram492_left 0 0 1 7 (-79459919534948) true = box27686_25_gram493_right := by decide +kernel

def box27686_25_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram493_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471))).map Grid.toRows)
def box27686_25_gram494_run0 : Option (Grid 12) := box27686_25_gram494_run0Rows.map Grid.ofRows
theorem box27686_25_gram494_run0_eq : (box27686_25_gram493_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471)) = box27686_25_gram494_run0 := by decide +kernel

theorem box27686_25_gram494_run : box27686_25_gram493_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471) = box27686_25_gram494_run0 :=
  box27686_25_gram494_run0_eq

def box27686_25_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram494_run0 0 0 1 10 (138329833747547) false).map Grid.toRows)
def box27686_25_gram494_left : Option (Grid 12) := box27686_25_gram494_leftRows.map Grid.ofRows
theorem box27686_25_gram494_left_eq : splitChild? row27686Orientation.signs box27686_25_gram494_run0 0 0 1 10 (138329833747547) false = box27686_25_gram494_left := by decide +kernel

def box27686_25_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram494_run0 0 0 1 10 (138329833747547) true).map Grid.toRows)
def box27686_25_gram494_right : Option (Grid 12) := box27686_25_gram494_rightRows.map Grid.ofRows
theorem box27686_25_gram494_right_eq : splitChild? row27686Orientation.signs box27686_25_gram494_run0 0 0 1 10 (138329833747547) true = box27686_25_gram494_right := by decide +kernel

theorem box27686_25_gram535_run : box27686_25_gram491_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram491_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram491_right

def box27686_25_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram491_right 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram535_left : Option (Grid 12) := box27686_25_gram535_leftRows.map Grid.ofRows
theorem box27686_25_gram535_left_eq : splitChild? row27686Orientation.signs box27686_25_gram491_right 0 0 1 7 (-72498875745469) false = box27686_25_gram535_left := by decide +kernel

def box27686_25_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram491_right 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram535_right : Option (Grid 12) := box27686_25_gram535_rightRows.map Grid.ofRows
theorem box27686_25_gram535_right_eq : splitChild? row27686Orientation.signs box27686_25_gram491_right 0 0 1 7 (-72498875745469) true = box27686_25_gram535_right := by decide +kernel

theorem box27686_25_gram536_run : box27686_25_gram535_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram535_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram535_left

def box27686_25_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram535_left 0 0 1 10 (163114394424090) false).map Grid.toRows)
def box27686_25_gram536_left : Option (Grid 12) := box27686_25_gram536_leftRows.map Grid.ofRows
theorem box27686_25_gram536_left_eq : splitChild? row27686Orientation.signs box27686_25_gram535_left 0 0 1 10 (163114394424090) false = box27686_25_gram536_left := by decide +kernel

def box27686_25_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram535_left 0 0 1 10 (163114394424090) true).map Grid.toRows)
def box27686_25_gram536_right : Option (Grid 12) := box27686_25_gram536_rightRows.map Grid.ofRows
theorem box27686_25_gram536_right_eq : splitChild? row27686Orientation.signs box27686_25_gram535_left 0 0 1 10 (163114394424090) true = box27686_25_gram536_right := by decide +kernel

def box27686_25_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram536_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_25_gram537_run0 : Option (Grid 12) := box27686_25_gram537_run0Rows.map Grid.ofRows
theorem box27686_25_gram537_run0_eq : (box27686_25_gram536_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_25_gram537_run0 := by decide +kernel

theorem box27686_25_gram537_run : box27686_25_gram536_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_25_gram537_run0 :=
  box27686_25_gram537_run0_eq

def box27686_25_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram537_run0 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram537_left : Option (Grid 12) := box27686_25_gram537_leftRows.map Grid.ofRows
theorem box27686_25_gram537_left_eq : splitChild? row27686Orientation.signs box27686_25_gram537_run0 0 0 3 7 (-3928857833464) false = box27686_25_gram537_left := by decide +kernel

def box27686_25_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram537_run0 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram537_right : Option (Grid 12) := box27686_25_gram537_rightRows.map Grid.ofRows
theorem box27686_25_gram537_right_eq : splitChild? row27686Orientation.signs box27686_25_gram537_run0 0 0 3 7 (-3928857833464) true = box27686_25_gram537_right := by decide +kernel

def box27686_25_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram537_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_25_gram538_run0 : Option (Grid 12) := box27686_25_gram538_run0Rows.map Grid.ofRows
theorem box27686_25_gram538_run0_eq : (box27686_25_gram537_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_25_gram538_run0 := by decide +kernel

theorem box27686_25_gram538_run : box27686_25_gram537_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_25_gram538_run0 :=
  box27686_25_gram538_run0_eq

def box27686_25_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram538_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
def box27686_25_gram538_left : Option (Grid 12) := box27686_25_gram538_leftRows.map Grid.ofRows
theorem box27686_25_gram538_left_eq : splitChild? row27686Orientation.signs box27686_25_gram538_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram538_left := by decide +kernel

def box27686_25_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram538_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
def box27686_25_gram538_right : Option (Grid 12) := box27686_25_gram538_rightRows.map Grid.ofRows
theorem box27686_25_gram538_right_eq : splitChild? row27686Orientation.signs box27686_25_gram538_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram538_right := by decide +kernel

def box27686_25_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram538_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371))).map Grid.toRows)
def box27686_25_gram539_run0 : Option (Grid 12) := box27686_25_gram539_run0Rows.map Grid.ofRows
theorem box27686_25_gram539_run0_eq : (box27686_25_gram538_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371)) = box27686_25_gram539_run0 := by decide +kernel

theorem box27686_25_gram539_run : box27686_25_gram538_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371) = box27686_25_gram539_run0 :=
  box27686_25_gram539_run0_eq

def box27686_25_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram539_run0 0 0 1 10 (140488580781974) false).map Grid.toRows)
def box27686_25_gram539_left : Option (Grid 12) := box27686_25_gram539_leftRows.map Grid.ofRows
theorem box27686_25_gram539_left_eq : splitChild? row27686Orientation.signs box27686_25_gram539_run0 0 0 1 10 (140488580781974) false = box27686_25_gram539_left := by decide +kernel

def box27686_25_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram539_run0 0 0 1 10 (140488580781974) true).map Grid.toRows)
def box27686_25_gram539_right : Option (Grid 12) := box27686_25_gram539_rightRows.map Grid.ofRows
theorem box27686_25_gram539_right_eq : splitChild? row27686Orientation.signs box27686_25_gram539_run0 0 0 1 10 (140488580781974) true = box27686_25_gram539_right := by decide +kernel

theorem box27686_25_gram540_run : box27686_25_gram539_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram539_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram539_left

def box27686_25_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram539_left 0 0 3 7 (-15735491598025) false).map Grid.toRows)
def box27686_25_gram540_left : Option (Grid 12) := box27686_25_gram540_leftRows.map Grid.ofRows
theorem box27686_25_gram540_left_eq : splitChild? row27686Orientation.signs box27686_25_gram539_left 0 0 3 7 (-15735491598025) false = box27686_25_gram540_left := by decide +kernel

def box27686_25_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram539_left 0 0 3 7 (-15735491598025) true).map Grid.toRows)
def box27686_25_gram540_right : Option (Grid 12) := box27686_25_gram540_rightRows.map Grid.ofRows
theorem box27686_25_gram540_right_eq : splitChild? row27686Orientation.signs box27686_25_gram539_left 0 0 3 7 (-15735491598025) true = box27686_25_gram540_right := by decide +kernel

def box27686_25_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram539_right.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
def box27686_25_gram569_run0 : Option (Grid 12) := box27686_25_gram569_run0Rows.map Grid.ofRows
theorem box27686_25_gram569_run0_eq : (box27686_25_gram539_right.bind (run row27686Orientation.signs 1 0xa341)) = box27686_25_gram569_run0 := by decide +kernel

theorem box27686_25_gram569_run : box27686_25_gram539_right.bind (run row27686Orientation.signs 1 0xa341) = box27686_25_gram569_run0 :=
  box27686_25_gram569_run0_eq

def box27686_25_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram569_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
def box27686_25_gram569_left : Option (Grid 12) := box27686_25_gram569_leftRows.map Grid.ofRows
theorem box27686_25_gram569_left_eq : splitChild? row27686Orientation.signs box27686_25_gram569_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram569_left := by decide +kernel

def box27686_25_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram569_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
def box27686_25_gram569_right : Option (Grid 12) := box27686_25_gram569_rightRows.map Grid.ofRows
theorem box27686_25_gram569_right_eq : splitChild? row27686Orientation.signs box27686_25_gram569_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram569_right := by decide +kernel

def box27686_25_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram538_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_25_gram602_run0 : Option (Grid 12) := box27686_25_gram602_run0Rows.map Grid.ofRows
theorem box27686_25_gram602_run0_eq : (box27686_25_gram538_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_25_gram602_run0 := by decide +kernel

theorem box27686_25_gram602_run : box27686_25_gram538_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_25_gram602_run0 :=
  box27686_25_gram602_run0_eq

def box27686_25_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram602_run0 0 0 1 10 (140488580781974) false).map Grid.toRows)
def box27686_25_gram602_left : Option (Grid 12) := box27686_25_gram602_leftRows.map Grid.ofRows
theorem box27686_25_gram602_left_eq : splitChild? row27686Orientation.signs box27686_25_gram602_run0 0 0 1 10 (140488580781974) false = box27686_25_gram602_left := by decide +kernel

def box27686_25_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram602_run0 0 0 1 10 (140488580781974) true).map Grid.toRows)
def box27686_25_gram602_right : Option (Grid 12) := box27686_25_gram602_rightRows.map Grid.ofRows
theorem box27686_25_gram602_right_eq : splitChild? row27686Orientation.signs box27686_25_gram602_run0 0 0 1 10 (140488580781974) true = box27686_25_gram602_right := by decide +kernel

theorem box27686_25_gram603_run : box27686_25_gram602_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram602_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram602_left

def box27686_25_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram602_left 0 0 3 7 (-15735491598025) false).map Grid.toRows)
def box27686_25_gram603_left : Option (Grid 12) := box27686_25_gram603_leftRows.map Grid.ofRows
theorem box27686_25_gram603_left_eq : splitChild? row27686Orientation.signs box27686_25_gram602_left 0 0 3 7 (-15735491598025) false = box27686_25_gram603_left := by decide +kernel

def box27686_25_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram602_left 0 0 3 7 (-15735491598025) true).map Grid.toRows)
def box27686_25_gram603_right : Option (Grid 12) := box27686_25_gram603_rightRows.map Grid.ofRows
theorem box27686_25_gram603_right_eq : splitChild? row27686Orientation.signs box27686_25_gram602_left 0 0 3 7 (-15735491598025) true = box27686_25_gram603_right := by decide +kernel

def box27686_25_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram603_left.bind (run row27686Orientation.signs 5 0x327075a3a37153717031))).map Grid.toRows)
def box27686_25_gram604_run0 : Option (Grid 12) := box27686_25_gram604_run0Rows.map Grid.ofRows
theorem box27686_25_gram604_run0_eq : (box27686_25_gram603_left.bind (run row27686Orientation.signs 5 0x327075a3a37153717031)) = box27686_25_gram604_run0 := by decide +kernel

theorem box27686_25_gram604_run : box27686_25_gram603_left.bind (run row27686Orientation.signs 5 0x327075a3a37153717031) = box27686_25_gram604_run0 :=
  box27686_25_gram604_run0_eq

def box27686_25_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram604_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
def box27686_25_gram604_left : Option (Grid 12) := box27686_25_gram604_leftRows.map Grid.ofRows
theorem box27686_25_gram604_left_eq : splitChild? row27686Orientation.signs box27686_25_gram604_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram604_left := by decide +kernel

def box27686_25_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram604_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
def box27686_25_gram604_right : Option (Grid 12) := box27686_25_gram604_rightRows.map Grid.ofRows
theorem box27686_25_gram604_right_eq : splitChild? row27686Orientation.signs box27686_25_gram604_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram604_right := by decide +kernel

theorem box27686_25_gram671_run : box27686_25_gram537_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram537_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram537_right

def box27686_25_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram537_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
def box27686_25_gram671_left : Option (Grid 12) := box27686_25_gram671_leftRows.map Grid.ofRows
theorem box27686_25_gram671_left_eq : splitChild? row27686Orientation.signs box27686_25_gram537_right 0 0 1 7 (-95180821442664) false = box27686_25_gram671_left := by decide +kernel

def box27686_25_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram537_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
def box27686_25_gram671_right : Option (Grid 12) := box27686_25_gram671_rightRows.map Grid.ofRows
theorem box27686_25_gram671_right_eq : splitChild? row27686Orientation.signs box27686_25_gram537_right 0 0 1 7 (-95180821442664) true = box27686_25_gram671_right := by decide +kernel

def box27686_25_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram671_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471))).map Grid.toRows)
def box27686_25_gram672_run0 : Option (Grid 12) := box27686_25_gram672_run0Rows.map Grid.ofRows
theorem box27686_25_gram672_run0_eq : (box27686_25_gram671_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471)) = box27686_25_gram672_run0 := by decide +kernel

theorem box27686_25_gram672_run : box27686_25_gram671_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471) = box27686_25_gram672_run0 :=
  box27686_25_gram672_run0_eq

def box27686_25_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram672_run0 0 0 1 10 (140488580781974) false).map Grid.toRows)
def box27686_25_gram672_left : Option (Grid 12) := box27686_25_gram672_leftRows.map Grid.ofRows
theorem box27686_25_gram672_left_eq : splitChild? row27686Orientation.signs box27686_25_gram672_run0 0 0 1 10 (140488580781974) false = box27686_25_gram672_left := by decide +kernel

def box27686_25_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram672_run0 0 0 1 10 (140488580781974) true).map Grid.toRows)
def box27686_25_gram672_right : Option (Grid 12) := box27686_25_gram672_rightRows.map Grid.ofRows
theorem box27686_25_gram672_right_eq : splitChild? row27686Orientation.signs box27686_25_gram672_run0 0 0 1 10 (140488580781974) true = box27686_25_gram672_right := by decide +kernel

def box27686_25_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram672_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram692_run0 : Option (Grid 12) := box27686_25_gram692_run0Rows.map Grid.ofRows
theorem box27686_25_gram692_run0_eq : (box27686_25_gram672_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram692_run0 := by decide +kernel

theorem box27686_25_gram692_run : box27686_25_gram672_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram692_run0 :=
  box27686_25_gram692_run0_eq

def box27686_25_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram692_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
def box27686_25_gram692_left : Option (Grid 12) := box27686_25_gram692_leftRows.map Grid.ofRows
theorem box27686_25_gram692_left_eq : splitChild? row27686Orientation.signs box27686_25_gram692_run0 0 0 3 7 (7877775931097) false = box27686_25_gram692_left := by decide +kernel

def box27686_25_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram692_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
def box27686_25_gram692_right : Option (Grid 12) := box27686_25_gram692_rightRows.map Grid.ofRows
theorem box27686_25_gram692_right_eq : splitChild? row27686Orientation.signs box27686_25_gram692_run0 0 0 3 7 (7877775931097) true = box27686_25_gram692_right := by decide +kernel

def box27686_25_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram671_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471))).map Grid.toRows)
def box27686_25_gram731_run0 : Option (Grid 12) := box27686_25_gram731_run0Rows.map Grid.ofRows
theorem box27686_25_gram731_run0_eq : (box27686_25_gram671_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471)) = box27686_25_gram731_run0 := by decide +kernel

theorem box27686_25_gram731_run : box27686_25_gram671_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471) = box27686_25_gram731_run0 :=
  box27686_25_gram731_run0_eq

def box27686_25_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram731_run0 0 0 1 10 (140488580781974) false).map Grid.toRows)
def box27686_25_gram731_left : Option (Grid 12) := box27686_25_gram731_leftRows.map Grid.ofRows
theorem box27686_25_gram731_left_eq : splitChild? row27686Orientation.signs box27686_25_gram731_run0 0 0 1 10 (140488580781974) false = box27686_25_gram731_left := by decide +kernel

def box27686_25_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram731_run0 0 0 1 10 (140488580781974) true).map Grid.toRows)
def box27686_25_gram731_right : Option (Grid 12) := box27686_25_gram731_rightRows.map Grid.ofRows
theorem box27686_25_gram731_right_eq : splitChild? row27686Orientation.signs box27686_25_gram731_run0 0 0 1 10 (140488580781974) true = box27686_25_gram731_right := by decide +kernel

def box27686_25_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram731_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
def box27686_25_gram732_run0 : Option (Grid 12) := box27686_25_gram732_run0Rows.map Grid.ofRows
theorem box27686_25_gram732_run0_eq : (box27686_25_gram731_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_25_gram732_run0 := by decide +kernel

theorem box27686_25_gram732_run : box27686_25_gram731_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_25_gram732_run0 :=
  box27686_25_gram732_run0_eq

def box27686_25_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
def box27686_25_gram732_left : Option (Grid 12) := box27686_25_gram732_leftRows.map Grid.ofRows
theorem box27686_25_gram732_left_eq : splitChild? row27686Orientation.signs box27686_25_gram732_run0 0 0 3 7 (7877775931097) false = box27686_25_gram732_left := by decide +kernel

def box27686_25_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
def box27686_25_gram732_right : Option (Grid 12) := box27686_25_gram732_rightRows.map Grid.ofRows
theorem box27686_25_gram732_right_eq : splitChild? row27686Orientation.signs box27686_25_gram732_run0 0 0 3 7 (7877775931097) true = box27686_25_gram732_right := by decide +kernel

def box27686_25_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram731_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_25_gram769_run0 : Option (Grid 12) := box27686_25_gram769_run0Rows.map Grid.ofRows
theorem box27686_25_gram769_run0_eq : (box27686_25_gram731_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_25_gram769_run0 := by decide +kernel

theorem box27686_25_gram769_run : box27686_25_gram731_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_25_gram769_run0 :=
  box27686_25_gram769_run0_eq

def box27686_25_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram769_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
def box27686_25_gram769_left : Option (Grid 12) := box27686_25_gram769_leftRows.map Grid.ofRows
theorem box27686_25_gram769_left_eq : splitChild? row27686Orientation.signs box27686_25_gram769_run0 0 0 3 7 (7877775931097) false = box27686_25_gram769_left := by decide +kernel

def box27686_25_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram769_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
def box27686_25_gram769_right : Option (Grid 12) := box27686_25_gram769_rightRows.map Grid.ofRows
theorem box27686_25_gram769_right_eq : splitChild? row27686Orientation.signs box27686_25_gram769_run0 0 0 3 7 (7877775931097) true = box27686_25_gram769_right := by decide +kernel

def box27686_25_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram535_right.bind (run row27686Orientation.signs 4 0x32707032a1737031))).map Grid.toRows)
def box27686_25_gram805_run0 : Option (Grid 12) := box27686_25_gram805_run0Rows.map Grid.ofRows
theorem box27686_25_gram805_run0_eq : (box27686_25_gram535_right.bind (run row27686Orientation.signs 4 0x32707032a1737031)) = box27686_25_gram805_run0 := by decide +kernel

theorem box27686_25_gram805_run : box27686_25_gram535_right.bind (run row27686Orientation.signs 4 0x32707032a1737031) = box27686_25_gram805_run0 :=
  box27686_25_gram805_run0_eq

def box27686_25_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram805_run0 0 0 1 10 (146931224088069) false).map Grid.toRows)
def box27686_25_gram805_left : Option (Grid 12) := box27686_25_gram805_leftRows.map Grid.ofRows
theorem box27686_25_gram805_left_eq : splitChild? row27686Orientation.signs box27686_25_gram805_run0 0 0 1 10 (146931224088069) false = box27686_25_gram805_left := by decide +kernel

def box27686_25_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram805_run0 0 0 1 10 (146931224088069) true).map Grid.toRows)
def box27686_25_gram805_right : Option (Grid 12) := box27686_25_gram805_rightRows.map Grid.ofRows
theorem box27686_25_gram805_right_eq : splitChild? row27686Orientation.signs box27686_25_gram805_run0 0 0 1 10 (146931224088069) true = box27686_25_gram805_right := by decide +kernel

theorem box27686_25_gram806_run : box27686_25_gram805_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram805_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram805_left

def box27686_25_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram805_left 0 0 3 7 (-3928857833464) false).map Grid.toRows)
def box27686_25_gram806_left : Option (Grid 12) := box27686_25_gram806_leftRows.map Grid.ofRows
theorem box27686_25_gram806_left_eq : splitChild? row27686Orientation.signs box27686_25_gram805_left 0 0 3 7 (-3928857833464) false = box27686_25_gram806_left := by decide +kernel

def box27686_25_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram805_left 0 0 3 7 (-3928857833464) true).map Grid.toRows)
def box27686_25_gram806_right : Option (Grid 12) := box27686_25_gram806_rightRows.map Grid.ofRows
theorem box27686_25_gram806_right_eq : splitChild? row27686Orientation.signs box27686_25_gram805_left 0 0 3 7 (-3928857833464) true = box27686_25_gram806_right := by decide +kernel

def box27686_25_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram806_left.bind (run row27686Orientation.signs 22 0x71322130321043a7217375a1a471a37132102173213032102173213032102173213032102173213075a33270))).map Grid.toRows)
def box27686_25_gram807_run0 : Option (Grid 12) := box27686_25_gram807_run0Rows.map Grid.ofRows
theorem box27686_25_gram807_run0_eq : (box27686_25_gram806_left.bind (run row27686Orientation.signs 22 0x71322130321043a7217375a1a471a37132102173213032102173213032102173213032102173213075a33270)) = box27686_25_gram807_run0 := by decide +kernel

theorem box27686_25_gram807_run : box27686_25_gram806_left.bind (run row27686Orientation.signs 22 0x71322130321043a7217375a1a471a37132102173213032102173213032102173213032102173213075a33270) = box27686_25_gram807_run0 :=
  box27686_25_gram807_run0_eq

def box27686_25_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram807_run0 0 0 1 7 (-56569021801344) false).map Grid.toRows)
def box27686_25_gram807_left : Option (Grid 12) := box27686_25_gram807_leftRows.map Grid.ofRows
theorem box27686_25_gram807_left_eq : splitChild? row27686Orientation.signs box27686_25_gram807_run0 0 0 1 7 (-56569021801344) false = box27686_25_gram807_left := by decide +kernel

def box27686_25_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram807_run0 0 0 1 7 (-56569021801344) true).map Grid.toRows)
def box27686_25_gram807_right : Option (Grid 12) := box27686_25_gram807_rightRows.map Grid.ofRows
theorem box27686_25_gram807_right_eq : splitChild? row27686Orientation.signs box27686_25_gram807_run0 0 0 1 7 (-56569021801344) true = box27686_25_gram807_right := by decide +kernel

theorem box27686_25_gram826_run : box27686_25_gram806_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram806_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram806_right

def box27686_25_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram806_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram826_left : Option (Grid 12) := box27686_25_gram826_leftRows.map Grid.ofRows
theorem box27686_25_gram826_left_eq : splitChild? row27686Orientation.signs box27686_25_gram806_right 0 0 1 7 (-49816930048274) false = box27686_25_gram826_left := by decide +kernel

def box27686_25_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram806_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram826_right : Option (Grid 12) := box27686_25_gram826_rightRows.map Grid.ofRows
theorem box27686_25_gram826_right_eq : splitChild? row27686Orientation.signs box27686_25_gram806_right 0 0 1 7 (-49816930048274) true = box27686_25_gram826_right := by decide +kernel

def box27686_25_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram826_left.bind (run row27686Orientation.signs 17 0x637232102173213032102173213032102173a931321043a72173a471a37192302130))).map Grid.toRows)
def box27686_25_gram827_run0 : Option (Grid 12) := box27686_25_gram827_run0Rows.map Grid.ofRows
theorem box27686_25_gram827_run0_eq : (box27686_25_gram826_left.bind (run row27686Orientation.signs 17 0x637232102173213032102173213032102173a931321043a72173a471a37192302130)) = box27686_25_gram827_run0 := by decide +kernel

theorem box27686_25_gram827_run : box27686_25_gram826_left.bind (run row27686Orientation.signs 17 0x637232102173213032102173213032102173a931321043a72173a471a37192302130) = box27686_25_gram827_run0 :=
  box27686_25_gram827_run0_eq

def box27686_25_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram827_run0 0 0 1 10 (132396995613964) false).map Grid.toRows)
def box27686_25_gram827_left : Option (Grid 12) := box27686_25_gram827_leftRows.map Grid.ofRows
theorem box27686_25_gram827_left_eq : splitChild? row27686Orientation.signs box27686_25_gram827_run0 0 0 1 10 (132396995613964) false = box27686_25_gram827_left := by decide +kernel

def box27686_25_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram827_run0 0 0 1 10 (132396995613964) true).map Grid.toRows)
def box27686_25_gram827_right : Option (Grid 12) := box27686_25_gram827_rightRows.map Grid.ofRows
theorem box27686_25_gram827_right_eq : splitChild? row27686Orientation.signs box27686_25_gram827_run0 0 0 1 10 (132396995613964) true = box27686_25_gram827_right := by decide +kernel

def box27686_25_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram827_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_25_gram828_run0 : Option (Grid 12) := box27686_25_gram828_run0Rows.map Grid.ofRows
theorem box27686_25_gram828_run0_eq : (box27686_25_gram827_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram828_run0 := by decide +kernel

theorem box27686_25_gram828_run : box27686_25_gram827_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram828_run0 :=
  box27686_25_gram828_run0_eq

def box27686_25_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram828_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
def box27686_25_gram828_left : Option (Grid 12) := box27686_25_gram828_leftRows.map Grid.ofRows
theorem box27686_25_gram828_left_eq : splitChild? row27686Orientation.signs box27686_25_gram828_run0 0 0 3 7 (7877775931097) false = box27686_25_gram828_left := by decide +kernel

def box27686_25_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram828_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
def box27686_25_gram828_right : Option (Grid 12) := box27686_25_gram828_rightRows.map Grid.ofRows
theorem box27686_25_gram828_right_eq : splitChild? row27686Orientation.signs box27686_25_gram828_run0 0 0 3 7 (7877775931097) true = box27686_25_gram828_right := by decide +kernel

def box27686_25_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram827_right.bind (run row27686Orientation.signs 4 0x645187a175a154a1))).map Grid.toRows)
def box27686_25_gram851_run0 : Option (Grid 12) := box27686_25_gram851_run0Rows.map Grid.ofRows
theorem box27686_25_gram851_run0_eq : (box27686_25_gram827_right.bind (run row27686Orientation.signs 4 0x645187a175a154a1)) = box27686_25_gram851_run0 := by decide +kernel

theorem box27686_25_gram851_run : box27686_25_gram827_right.bind (run row27686Orientation.signs 4 0x645187a175a154a1) = box27686_25_gram851_run0 :=
  box27686_25_gram851_run0_eq

def box27686_25_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram851_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
def box27686_25_gram851_left : Option (Grid 12) := box27686_25_gram851_leftRows.map Grid.ofRows
theorem box27686_25_gram851_left_eq : splitChild? row27686Orientation.signs box27686_25_gram851_run0 0 0 3 7 (7877775931097) false = box27686_25_gram851_left := by decide +kernel

def box27686_25_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram851_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
def box27686_25_gram851_right : Option (Grid 12) := box27686_25_gram851_rightRows.map Grid.ofRows
theorem box27686_25_gram851_right_eq : splitChild? row27686Orientation.signs box27686_25_gram851_run0 0 0 3 7 (7877775931097) true = box27686_25_gram851_right := by decide +kernel

theorem box27686_25_gram859_run : box27686_25_gram851_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram851_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram851_right

def box27686_25_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram851_right 0 0 1 7 (-61157902896872) false).map Grid.toRows)
def box27686_25_gram859_left : Option (Grid 12) := box27686_25_gram859_leftRows.map Grid.ofRows
theorem box27686_25_gram859_left_eq : splitChild? row27686Orientation.signs box27686_25_gram851_right 0 0 1 7 (-61157902896872) false = box27686_25_gram859_left := by decide +kernel

def box27686_25_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram851_right 0 0 1 7 (-61157902896872) true).map Grid.toRows)
def box27686_25_gram859_right : Option (Grid 12) := box27686_25_gram859_rightRows.map Grid.ofRows
theorem box27686_25_gram859_right_eq : splitChild? row27686Orientation.signs box27686_25_gram851_right 0 0 1 7 (-61157902896872) true = box27686_25_gram859_right := by decide +kernel

theorem box27686_25_gram888_run : box27686_25_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram0_right

def box27686_25_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_right 0 0 3 7 (114137479812149) false).map Grid.toRows)
def box27686_25_gram888_left : Option (Grid 12) := box27686_25_gram888_leftRows.map Grid.ofRows
theorem box27686_25_gram888_left_eq : splitChild? row27686Orientation.signs box27686_25_gram0_right 0 0 3 7 (114137479812149) false = box27686_25_gram888_left := by decide +kernel

def box27686_25_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram0_right 0 0 3 7 (114137479812149) true).map Grid.toRows)
def box27686_25_gram888_right : Option (Grid 12) := box27686_25_gram888_rightRows.map Grid.ofRows
theorem box27686_25_gram888_right_eq : splitChild? row27686Orientation.signs box27686_25_gram0_right 0 0 3 7 (114137479812149) true = box27686_25_gram888_right := by decide +kernel

theorem box27686_25_gram889_run : box27686_25_gram888_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram888_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram888_left

def box27686_25_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram888_left 0 0 1 7 (-117862767139859) false).map Grid.toRows)
def box27686_25_gram889_left : Option (Grid 12) := box27686_25_gram889_leftRows.map Grid.ofRows
theorem box27686_25_gram889_left_eq : splitChild? row27686Orientation.signs box27686_25_gram888_left 0 0 1 7 (-117862767139859) false = box27686_25_gram889_left := by decide +kernel

def box27686_25_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram888_left 0 0 1 7 (-117862767139859) true).map Grid.toRows)
def box27686_25_gram889_right : Option (Grid 12) := box27686_25_gram889_rightRows.map Grid.ofRows
theorem box27686_25_gram889_right_eq : splitChild? row27686Orientation.signs box27686_25_gram888_left 0 0 1 7 (-117862767139859) true = box27686_25_gram889_right := by decide +kernel

theorem box27686_25_gram943_run : box27686_25_gram889_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram889_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram889_right

def box27686_25_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram889_right 0 0 1 10 (117862767139859) false).map Grid.toRows)
def box27686_25_gram943_left : Option (Grid 12) := box27686_25_gram943_leftRows.map Grid.ofRows
theorem box27686_25_gram943_left_eq : splitChild? row27686Orientation.signs box27686_25_gram889_right 0 0 1 10 (117862767139859) false = box27686_25_gram943_left := by decide +kernel

def box27686_25_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram889_right 0 0 1 10 (117862767139859) true).map Grid.toRows)
def box27686_25_gram943_right : Option (Grid 12) := box27686_25_gram943_rightRows.map Grid.ofRows
theorem box27686_25_gram943_right_eq : splitChild? row27686Orientation.signs box27686_25_gram889_right 0 0 1 10 (117862767139859) true = box27686_25_gram943_right := by decide +kernel

theorem box27686_25_gram944_run : box27686_25_gram943_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram943_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram943_left

def box27686_25_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram943_left 0 0 3 7 (66910944753904) false).map Grid.toRows)
def box27686_25_gram944_left : Option (Grid 12) := box27686_25_gram944_leftRows.map Grid.ofRows
theorem box27686_25_gram944_left_eq : splitChild? row27686Orientation.signs box27686_25_gram943_left 0 0 3 7 (66910944753904) false = box27686_25_gram944_left := by decide +kernel

def box27686_25_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram943_left 0 0 3 7 (66910944753904) true).map Grid.toRows)
def box27686_25_gram944_right : Option (Grid 12) := box27686_25_gram944_rightRows.map Grid.ofRows
theorem box27686_25_gram944_right_eq : splitChild? row27686Orientation.signs box27686_25_gram943_left 0 0 3 7 (66910944753904) true = box27686_25_gram944_right := by decide +kernel

theorem box27686_25_gram945_run : box27686_25_gram944_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram944_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram944_left

def box27686_25_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram944_left 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram945_left : Option (Grid 12) := box27686_25_gram945_leftRows.map Grid.ofRows
theorem box27686_25_gram945_left_eq : splitChild? row27686Orientation.signs box27686_25_gram944_left 0 0 1 7 (-72498875745469) false = box27686_25_gram945_left := by decide +kernel

def box27686_25_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram944_left 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram945_right : Option (Grid 12) := box27686_25_gram945_rightRows.map Grid.ofRows
theorem box27686_25_gram945_right_eq : splitChild? row27686Orientation.signs box27686_25_gram944_left 0 0 1 7 (-72498875745469) true = box27686_25_gram945_right := by decide +kernel

theorem box27686_25_gram946_run : box27686_25_gram945_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram945_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram945_left

def box27686_25_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram945_left 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram946_left : Option (Grid 12) := box27686_25_gram946_leftRows.map Grid.ofRows
theorem box27686_25_gram946_left_eq : splitChild? row27686Orientation.signs box27686_25_gram945_left 0 0 1 10 (72498875745468) false = box27686_25_gram946_left := by decide +kernel

def box27686_25_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram945_left 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram946_right : Option (Grid 12) := box27686_25_gram946_rightRows.map Grid.ofRows
theorem box27686_25_gram946_right_eq : splitChild? row27686Orientation.signs box27686_25_gram945_left 0 0 1 10 (72498875745468) true = box27686_25_gram946_right := by decide +kernel

theorem box27686_25_gram1031_run : box27686_25_gram945_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram945_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram945_right

def box27686_25_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram945_right 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram1031_left : Option (Grid 12) := box27686_25_gram1031_leftRows.map Grid.ofRows
theorem box27686_25_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_25_gram945_right 0 0 1 10 (72498875745468) false = box27686_25_gram1031_left := by decide +kernel

def box27686_25_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram945_right 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram1031_right : Option (Grid 12) := box27686_25_gram1031_rightRows.map Grid.ofRows
theorem box27686_25_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_25_gram945_right 0 0 1 10 (72498875745468) true = box27686_25_gram1031_right := by decide +kernel

theorem box27686_25_gram1032_run : box27686_25_gram1031_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1031_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1031_left

def box27686_25_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1031_left 0 0 3 7 (43297677224781) false).map Grid.toRows)
def box27686_25_gram1032_left : Option (Grid 12) := box27686_25_gram1032_leftRows.map Grid.ofRows
theorem box27686_25_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1031_left 0 0 3 7 (43297677224781) false = box27686_25_gram1032_left := by decide +kernel

def box27686_25_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1031_left 0 0 3 7 (43297677224781) true).map Grid.toRows)
def box27686_25_gram1032_right : Option (Grid 12) := box27686_25_gram1032_rightRows.map Grid.ofRows
theorem box27686_25_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1031_left 0 0 3 7 (43297677224781) true = box27686_25_gram1032_right := by decide +kernel

theorem box27686_25_gram1033_run : box27686_25_gram1032_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1032_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1032_left

def box27686_25_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1032_left 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1033_left : Option (Grid 12) := box27686_25_gram1033_leftRows.map Grid.ofRows
theorem box27686_25_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1032_left 0 0 1 7 (-49816930048274) false = box27686_25_gram1033_left := by decide +kernel

def box27686_25_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1032_left 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1033_right : Option (Grid 12) := box27686_25_gram1033_rightRows.map Grid.ofRows
theorem box27686_25_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1032_left 0 0 1 7 (-49816930048274) true = box27686_25_gram1033_right := by decide +kernel

theorem box27686_25_gram1050_run : box27686_25_gram1032_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1032_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1032_right

def box27686_25_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1032_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1050_left : Option (Grid 12) := box27686_25_gram1050_leftRows.map Grid.ofRows
theorem box27686_25_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1032_right 0 0 1 7 (-49816930048274) false = box27686_25_gram1050_left := by decide +kernel

def box27686_25_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1032_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1050_right : Option (Grid 12) := box27686_25_gram1050_rightRows.map Grid.ofRows
theorem box27686_25_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1032_right 0 0 1 7 (-49816930048274) true = box27686_25_gram1050_right := by decide +kernel

def box27686_25_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1050_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_25_gram1054_run0 : Option (Grid 12) := box27686_25_gram1054_run0Rows.map Grid.ofRows
theorem box27686_25_gram1054_run0_eq : (box27686_25_gram1050_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1054_run0 := by decide +kernel

theorem box27686_25_gram1054_run : box27686_25_gram1050_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1054_run0 :=
  box27686_25_gram1054_run0_eq

def box27686_25_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1054_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
def box27686_25_gram1054_left : Option (Grid 12) := box27686_25_gram1054_leftRows.map Grid.ofRows
theorem box27686_25_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1054_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1054_left := by decide +kernel

def box27686_25_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1054_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
def box27686_25_gram1054_right : Option (Grid 12) := box27686_25_gram1054_rightRows.map Grid.ofRows
theorem box27686_25_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1054_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1054_right := by decide +kernel

theorem box27686_25_gram1075_run : box27686_25_gram1031_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1031_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1031_right

def box27686_25_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1031_right 0 0 3 7 (43297677224781) false).map Grid.toRows)
def box27686_25_gram1075_left : Option (Grid 12) := box27686_25_gram1075_leftRows.map Grid.ofRows
theorem box27686_25_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1031_right 0 0 3 7 (43297677224781) false = box27686_25_gram1075_left := by decide +kernel

def box27686_25_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1031_right 0 0 3 7 (43297677224781) true).map Grid.toRows)
def box27686_25_gram1075_right : Option (Grid 12) := box27686_25_gram1075_rightRows.map Grid.ofRows
theorem box27686_25_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1031_right 0 0 3 7 (43297677224781) true = box27686_25_gram1075_right := by decide +kernel

theorem box27686_25_gram1076_run : box27686_25_gram1075_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1075_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1075_left

def box27686_25_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1075_left 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1076_left : Option (Grid 12) := box27686_25_gram1076_leftRows.map Grid.ofRows
theorem box27686_25_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1075_left 0 0 1 7 (-49816930048274) false = box27686_25_gram1076_left := by decide +kernel

def box27686_25_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1075_left 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1076_right : Option (Grid 12) := box27686_25_gram1076_rightRows.map Grid.ofRows
theorem box27686_25_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1075_left 0 0 1 7 (-49816930048274) true = box27686_25_gram1076_right := by decide +kernel

def box27686_25_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1076_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_25_gram1077_run0 : Option (Grid 12) := box27686_25_gram1077_run0Rows.map Grid.ofRows
theorem box27686_25_gram1077_run0_eq : (box27686_25_gram1076_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram1077_run0 := by decide +kernel

theorem box27686_25_gram1077_run : box27686_25_gram1076_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram1077_run0 :=
  box27686_25_gram1077_run0_eq

def box27686_25_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1077_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1077_left : Option (Grid 12) := box27686_25_gram1077_leftRows.map Grid.ofRows
theorem box27686_25_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1077_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1077_left := by decide +kernel

def box27686_25_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1077_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1077_right : Option (Grid 12) := box27686_25_gram1077_rightRows.map Grid.ofRows
theorem box27686_25_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1077_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1077_right := by decide +kernel

def box27686_25_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1077_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_25_gram1085_run0 : Option (Grid 12) := box27686_25_gram1085_run0Rows.map Grid.ofRows
theorem box27686_25_gram1085_run0_eq : (box27686_25_gram1077_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_25_gram1085_run0 := by decide +kernel

theorem box27686_25_gram1085_run : box27686_25_gram1077_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_25_gram1085_run0 :=
  box27686_25_gram1085_run0_eq

def box27686_25_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1085_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1085_left : Option (Grid 12) := box27686_25_gram1085_leftRows.map Grid.ofRows
theorem box27686_25_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1085_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1085_left := by decide +kernel

def box27686_25_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1085_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1085_right : Option (Grid 12) := box27686_25_gram1085_rightRows.map Grid.ofRows
theorem box27686_25_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1085_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1085_right := by decide +kernel

def box27686_25_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1076_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021303210))).map Grid.toRows)
def box27686_25_gram1102_run0 : Option (Grid 12) := box27686_25_gram1102_run0Rows.map Grid.ofRows
theorem box27686_25_gram1102_run0_eq : (box27686_25_gram1076_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021303210)) = box27686_25_gram1102_run0 := by decide +kernel

theorem box27686_25_gram1102_run : box27686_25_gram1076_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021303210) = box27686_25_gram1102_run0 :=
  box27686_25_gram1102_run0_eq

def box27686_25_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1102_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1102_left : Option (Grid 12) := box27686_25_gram1102_leftRows.map Grid.ofRows
theorem box27686_25_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1102_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1102_left := by decide +kernel

def box27686_25_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1102_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1102_right : Option (Grid 12) := box27686_25_gram1102_rightRows.map Grid.ofRows
theorem box27686_25_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1102_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1102_right := by decide +kernel

theorem box27686_25_gram1123_run : box27686_25_gram1075_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1075_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1075_right

def box27686_25_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1075_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1123_left : Option (Grid 12) := box27686_25_gram1123_leftRows.map Grid.ofRows
theorem box27686_25_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1075_right 0 0 1 7 (-49816930048274) false = box27686_25_gram1123_left := by decide +kernel

def box27686_25_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1075_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1123_right : Option (Grid 12) := box27686_25_gram1123_rightRows.map Grid.ofRows
theorem box27686_25_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1075_right 0 0 1 7 (-49816930048274) true = box27686_25_gram1123_right := by decide +kernel

def box27686_25_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1123_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_25_gram1124_run0 : Option (Grid 12) := box27686_25_gram1124_run0Rows.map Grid.ofRows
theorem box27686_25_gram1124_run0_eq : (box27686_25_gram1123_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_25_gram1124_run0 := by decide +kernel

theorem box27686_25_gram1124_run : box27686_25_gram1123_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_25_gram1124_run0 :=
  box27686_25_gram1124_run0_eq

def box27686_25_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1124_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1124_left : Option (Grid 12) := box27686_25_gram1124_leftRows.map Grid.ofRows
theorem box27686_25_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1124_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1124_left := by decide +kernel

def box27686_25_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1124_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1124_right : Option (Grid 12) := box27686_25_gram1124_rightRows.map Grid.ofRows
theorem box27686_25_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1124_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1124_right := by decide +kernel

def box27686_25_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1123_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_25_gram1147_run0 : Option (Grid 12) := box27686_25_gram1147_run0Rows.map Grid.ofRows
theorem box27686_25_gram1147_run0_eq : (box27686_25_gram1123_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1147_run0 := by decide +kernel

theorem box27686_25_gram1147_run : box27686_25_gram1123_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1147_run0 :=
  box27686_25_gram1147_run0_eq

def box27686_25_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1147_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1147_left : Option (Grid 12) := box27686_25_gram1147_leftRows.map Grid.ofRows
theorem box27686_25_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1147_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1147_left := by decide +kernel

def box27686_25_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1147_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1147_right : Option (Grid 12) := box27686_25_gram1147_rightRows.map Grid.ofRows
theorem box27686_25_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1147_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1147_right := by decide +kernel

def box27686_25_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1147_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_25_gram1165_run0 : Option (Grid 12) := box27686_25_gram1165_run0Rows.map Grid.ofRows
theorem box27686_25_gram1165_run0_eq : (box27686_25_gram1147_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram1165_run0 := by decide +kernel

theorem box27686_25_gram1165_run : box27686_25_gram1147_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram1165_run0 :=
  box27686_25_gram1165_run0_eq

def box27686_25_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1165_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram1165_left : Option (Grid 12) := box27686_25_gram1165_leftRows.map Grid.ofRows
theorem box27686_25_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1165_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1165_left := by decide +kernel

def box27686_25_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1165_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram1165_right : Option (Grid 12) := box27686_25_gram1165_rightRows.map Grid.ofRows
theorem box27686_25_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1165_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1165_right := by decide +kernel

theorem box27686_25_gram1190_run : box27686_25_gram944_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram944_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram944_right

def box27686_25_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram944_right 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram1190_left : Option (Grid 12) := box27686_25_gram1190_leftRows.map Grid.ofRows
theorem box27686_25_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_25_gram944_right 0 0 1 7 (-72498875745469) false = box27686_25_gram1190_left := by decide +kernel

def box27686_25_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram944_right 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram1190_right : Option (Grid 12) := box27686_25_gram1190_rightRows.map Grid.ofRows
theorem box27686_25_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_25_gram944_right 0 0 1 7 (-72498875745469) true = box27686_25_gram1190_right := by decide +kernel

theorem box27686_25_gram1246_run : box27686_25_gram1190_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1190_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1190_right

def box27686_25_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1190_right 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram1246_left : Option (Grid 12) := box27686_25_gram1246_leftRows.map Grid.ofRows
theorem box27686_25_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1190_right 0 0 1 10 (72498875745468) false = box27686_25_gram1246_left := by decide +kernel

def box27686_25_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1190_right 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram1246_right : Option (Grid 12) := box27686_25_gram1246_rightRows.map Grid.ofRows
theorem box27686_25_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1190_right 0 0 1 10 (72498875745468) true = box27686_25_gram1246_right := by decide +kernel

theorem box27686_25_gram1247_run : box27686_25_gram1246_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1246_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1246_left

def box27686_25_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1246_left 0 0 3 7 (90524212283026) false).map Grid.toRows)
def box27686_25_gram1247_left : Option (Grid 12) := box27686_25_gram1247_leftRows.map Grid.ofRows
theorem box27686_25_gram1247_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1246_left 0 0 3 7 (90524212283026) false = box27686_25_gram1247_left := by decide +kernel

def box27686_25_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1246_left 0 0 3 7 (90524212283026) true).map Grid.toRows)
def box27686_25_gram1247_right : Option (Grid 12) := box27686_25_gram1247_rightRows.map Grid.ofRows
theorem box27686_25_gram1247_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1246_left 0 0 3 7 (90524212283026) true = box27686_25_gram1247_right := by decide +kernel

theorem box27686_25_gram1248_run : box27686_25_gram1247_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1247_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1247_left

def box27686_25_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1247_left 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1248_left : Option (Grid 12) := box27686_25_gram1248_leftRows.map Grid.ofRows
theorem box27686_25_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1247_left 0 0 1 7 (-49816930048274) false = box27686_25_gram1248_left := by decide +kernel

def box27686_25_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1247_left 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1248_right : Option (Grid 12) := box27686_25_gram1248_rightRows.map Grid.ofRows
theorem box27686_25_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1247_left 0 0 1 7 (-49816930048274) true = box27686_25_gram1248_right := by decide +kernel

theorem box27686_25_gram1252_run : box27686_25_gram1248_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1248_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1248_right

def box27686_25_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1248_right 0 0 1 10 (49816930048273) false).map Grid.toRows)
def box27686_25_gram1252_left : Option (Grid 12) := box27686_25_gram1252_leftRows.map Grid.ofRows
theorem box27686_25_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1248_right 0 0 1 10 (49816930048273) false = box27686_25_gram1252_left := by decide +kernel

def box27686_25_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1248_right 0 0 1 10 (49816930048273) true).map Grid.toRows)
def box27686_25_gram1252_right : Option (Grid 12) := box27686_25_gram1252_rightRows.map Grid.ofRows
theorem box27686_25_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1248_right 0 0 1 10 (49816930048273) true = box27686_25_gram1252_right := by decide +kernel

def box27686_25_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1252_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_25_gram1268_run0 : Option (Grid 12) := box27686_25_gram1268_run0Rows.map Grid.ofRows
theorem box27686_25_gram1268_run0_eq : (box27686_25_gram1252_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_25_gram1268_run0 := by decide +kernel

theorem box27686_25_gram1268_run : box27686_25_gram1252_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_25_gram1268_run0 :=
  box27686_25_gram1268_run0_eq

def box27686_25_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1268_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram1268_left : Option (Grid 12) := box27686_25_gram1268_leftRows.map Grid.ofRows
theorem box27686_25_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1268_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1268_left := by decide +kernel

def box27686_25_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1268_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram1268_right : Option (Grid 12) := box27686_25_gram1268_rightRows.map Grid.ofRows
theorem box27686_25_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1268_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1268_right := by decide +kernel

theorem box27686_25_gram1293_run : box27686_25_gram1247_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1247_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1247_right

def box27686_25_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1247_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1293_left : Option (Grid 12) := box27686_25_gram1293_leftRows.map Grid.ofRows
theorem box27686_25_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1247_right 0 0 1 7 (-49816930048274) false = box27686_25_gram1293_left := by decide +kernel

def box27686_25_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1247_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1293_right : Option (Grid 12) := box27686_25_gram1293_rightRows.map Grid.ofRows
theorem box27686_25_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1247_right 0 0 1 7 (-49816930048274) true = box27686_25_gram1293_right := by decide +kernel

theorem box27686_25_gram1297_run : box27686_25_gram1293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1293_right

def box27686_25_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1293_right 0 0 1 10 (49816930048273) false).map Grid.toRows)
def box27686_25_gram1297_left : Option (Grid 12) := box27686_25_gram1297_leftRows.map Grid.ofRows
theorem box27686_25_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1293_right 0 0 1 10 (49816930048273) false = box27686_25_gram1297_left := by decide +kernel

def box27686_25_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1293_right 0 0 1 10 (49816930048273) true).map Grid.toRows)
def box27686_25_gram1297_right : Option (Grid 12) := box27686_25_gram1297_rightRows.map Grid.ofRows
theorem box27686_25_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1293_right 0 0 1 10 (49816930048273) true = box27686_25_gram1297_right := by decide +kernel

theorem box27686_25_gram1309_run : box27686_25_gram1297_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1297_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1297_right

def box27686_25_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1297_right 0 0 3 7 (102330846047587) false).map Grid.toRows)
def box27686_25_gram1309_left : Option (Grid 12) := box27686_25_gram1309_leftRows.map Grid.ofRows
theorem box27686_25_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1297_right 0 0 3 7 (102330846047587) false = box27686_25_gram1309_left := by decide +kernel

def box27686_25_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1297_right 0 0 3 7 (102330846047587) true).map Grid.toRows)
def box27686_25_gram1309_right : Option (Grid 12) := box27686_25_gram1309_rightRows.map Grid.ofRows
theorem box27686_25_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1297_right 0 0 3 7 (102330846047587) true = box27686_25_gram1309_right := by decide +kernel

theorem box27686_25_gram1336_run : box27686_25_gram1246_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1246_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1246_right

def box27686_25_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1246_right 0 0 3 7 (90524212283026) false).map Grid.toRows)
def box27686_25_gram1336_left : Option (Grid 12) := box27686_25_gram1336_leftRows.map Grid.ofRows
theorem box27686_25_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1246_right 0 0 3 7 (90524212283026) false = box27686_25_gram1336_left := by decide +kernel

def box27686_25_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1246_right 0 0 3 7 (90524212283026) true).map Grid.toRows)
def box27686_25_gram1336_right : Option (Grid 12) := box27686_25_gram1336_rightRows.map Grid.ofRows
theorem box27686_25_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1246_right 0 0 3 7 (90524212283026) true = box27686_25_gram1336_right := by decide +kernel

theorem box27686_25_gram1337_run : box27686_25_gram1336_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1336_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1336_left

def box27686_25_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1336_left 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1337_left : Option (Grid 12) := box27686_25_gram1337_leftRows.map Grid.ofRows
theorem box27686_25_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1336_left 0 0 1 7 (-49816930048274) false = box27686_25_gram1337_left := by decide +kernel

def box27686_25_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1336_left 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1337_right : Option (Grid 12) := box27686_25_gram1337_rightRows.map Grid.ofRows
theorem box27686_25_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1336_left 0 0 1 7 (-49816930048274) true = box27686_25_gram1337_right := by decide +kernel

theorem box27686_25_gram1359_run : box27686_25_gram1337_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1337_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1337_right

def box27686_25_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1337_right 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1359_left : Option (Grid 12) := box27686_25_gram1359_leftRows.map Grid.ofRows
theorem box27686_25_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1337_right 0 0 1 10 (95180821442663) false = box27686_25_gram1359_left := by decide +kernel

def box27686_25_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1337_right 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1359_right : Option (Grid 12) := box27686_25_gram1359_rightRows.map Grid.ofRows
theorem box27686_25_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1337_right 0 0 1 10 (95180821442663) true = box27686_25_gram1359_right := by decide +kernel

theorem box27686_25_gram1360_run : box27686_25_gram1359_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1359_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1359_left

def box27686_25_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1359_left 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram1360_left : Option (Grid 12) := box27686_25_gram1360_leftRows.map Grid.ofRows
theorem box27686_25_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1359_left 0 0 3 7 (78717578518465) false = box27686_25_gram1360_left := by decide +kernel

def box27686_25_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1359_left 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram1360_right : Option (Grid 12) := box27686_25_gram1360_rightRows.map Grid.ofRows
theorem box27686_25_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1359_left 0 0 3 7 (78717578518465) true = box27686_25_gram1360_right := by decide +kernel

theorem box27686_25_gram1395_run : box27686_25_gram1359_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1359_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1359_right

def box27686_25_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1359_right 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram1395_left : Option (Grid 12) := box27686_25_gram1395_leftRows.map Grid.ofRows
theorem box27686_25_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1359_right 0 0 3 7 (78717578518465) false = box27686_25_gram1395_left := by decide +kernel

def box27686_25_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1359_right 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram1395_right : Option (Grid 12) := box27686_25_gram1395_rightRows.map Grid.ofRows
theorem box27686_25_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1359_right 0 0 3 7 (78717578518465) true = box27686_25_gram1395_right := by decide +kernel

theorem box27686_25_gram1440_run : box27686_25_gram1336_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1336_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1336_right

def box27686_25_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1336_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1440_left : Option (Grid 12) := box27686_25_gram1440_leftRows.map Grid.ofRows
theorem box27686_25_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1336_right 0 0 1 7 (-49816930048274) false = box27686_25_gram1440_left := by decide +kernel

def box27686_25_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1336_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1440_right : Option (Grid 12) := box27686_25_gram1440_rightRows.map Grid.ofRows
theorem box27686_25_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1336_right 0 0 1 7 (-49816930048274) true = box27686_25_gram1440_right := by decide +kernel

def box27686_25_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1440_left.bind (run row27686Orientation.signs 5 0x21303210213032718731))).map Grid.toRows)
def box27686_25_gram1441_run0 : Option (Grid 12) := box27686_25_gram1441_run0Rows.map Grid.ofRows
theorem box27686_25_gram1441_run0_eq : (box27686_25_gram1440_left.bind (run row27686Orientation.signs 5 0x21303210213032718731)) = box27686_25_gram1441_run0 := by decide +kernel

theorem box27686_25_gram1441_run : box27686_25_gram1440_left.bind (run row27686Orientation.signs 5 0x21303210213032718731) = box27686_25_gram1441_run0 :=
  box27686_25_gram1441_run0_eq

def box27686_25_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1441_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1441_left : Option (Grid 12) := box27686_25_gram1441_leftRows.map Grid.ofRows
theorem box27686_25_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1441_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1441_left := by decide +kernel

def box27686_25_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1441_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1441_right : Option (Grid 12) := box27686_25_gram1441_rightRows.map Grid.ofRows
theorem box27686_25_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1441_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1441_right := by decide +kernel

def box27686_25_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1441_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_25_gram1445_run0 : Option (Grid 12) := box27686_25_gram1445_run0Rows.map Grid.ofRows
theorem box27686_25_gram1445_run0_eq : (box27686_25_gram1441_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram1445_run0 := by decide +kernel

theorem box27686_25_gram1445_run : box27686_25_gram1441_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram1445_run0 :=
  box27686_25_gram1445_run0_eq

def box27686_25_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1445_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
def box27686_25_gram1445_left : Option (Grid 12) := box27686_25_gram1445_leftRows.map Grid.ofRows
theorem box27686_25_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1445_run0 0 0 3 7 (102330846047587) false = box27686_25_gram1445_left := by decide +kernel

def box27686_25_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1445_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
def box27686_25_gram1445_right : Option (Grid 12) := box27686_25_gram1445_rightRows.map Grid.ofRows
theorem box27686_25_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1445_run0 0 0 3 7 (102330846047587) true = box27686_25_gram1445_right := by decide +kernel

theorem box27686_25_gram1470_run : box27686_25_gram1440_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1440_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1440_right

def box27686_25_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1440_right 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram1470_left : Option (Grid 12) := box27686_25_gram1470_leftRows.map Grid.ofRows
theorem box27686_25_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1440_right 0 0 1 10 (95180821442663) false = box27686_25_gram1470_left := by decide +kernel

def box27686_25_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1440_right 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram1470_right : Option (Grid 12) := box27686_25_gram1470_rightRows.map Grid.ofRows
theorem box27686_25_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1440_right 0 0 1 10 (95180821442663) true = box27686_25_gram1470_right := by decide +kernel

theorem box27686_25_gram1471_run : box27686_25_gram1470_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1470_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1470_left

def box27686_25_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1470_left 0 0 3 7 (102330846047587) false).map Grid.toRows)
def box27686_25_gram1471_left : Option (Grid 12) := box27686_25_gram1471_leftRows.map Grid.ofRows
theorem box27686_25_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1470_left 0 0 3 7 (102330846047587) false = box27686_25_gram1471_left := by decide +kernel

def box27686_25_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1470_left 0 0 3 7 (102330846047587) true).map Grid.toRows)
def box27686_25_gram1471_right : Option (Grid 12) := box27686_25_gram1471_rightRows.map Grid.ofRows
theorem box27686_25_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1470_left 0 0 3 7 (102330846047587) true = box27686_25_gram1471_right := by decide +kernel

def box27686_25_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1471_left.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_25_gram1472_run0 : Option (Grid 12) := box27686_25_gram1472_run0Rows.map Grid.ofRows
theorem box27686_25_gram1472_run0_eq : (box27686_25_gram1471_left.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_25_gram1472_run0 := by decide +kernel

theorem box27686_25_gram1472_run : box27686_25_gram1471_left.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_25_gram1472_run0 :=
  box27686_25_gram1472_run0_eq

def box27686_25_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1472_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
def box27686_25_gram1472_left : Option (Grid 12) := box27686_25_gram1472_leftRows.map Grid.ofRows
theorem box27686_25_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1472_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1472_left := by decide +kernel

def box27686_25_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1472_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
def box27686_25_gram1472_right : Option (Grid 12) := box27686_25_gram1472_rightRows.map Grid.ofRows
theorem box27686_25_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1472_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1472_right := by decide +kernel

def box27686_25_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1471_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_25_gram1493_run0 : Option (Grid 12) := box27686_25_gram1493_run0Rows.map Grid.ofRows
theorem box27686_25_gram1493_run0_eq : (box27686_25_gram1471_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_25_gram1493_run0 := by decide +kernel

theorem box27686_25_gram1493_run : box27686_25_gram1471_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_25_gram1493_run0 :=
  box27686_25_gram1493_run0_eq

def box27686_25_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1493_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
def box27686_25_gram1493_left : Option (Grid 12) := box27686_25_gram1493_leftRows.map Grid.ofRows
theorem box27686_25_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1493_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1493_left := by decide +kernel

def box27686_25_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1493_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
def box27686_25_gram1493_right : Option (Grid 12) := box27686_25_gram1493_rightRows.map Grid.ofRows
theorem box27686_25_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1493_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1493_right := by decide +kernel

theorem box27686_25_gram1518_run : box27686_25_gram1470_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1470_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1470_right

def box27686_25_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1470_right 0 0 3 7 (102330846047587) false).map Grid.toRows)
def box27686_25_gram1518_left : Option (Grid 12) := box27686_25_gram1518_leftRows.map Grid.ofRows
theorem box27686_25_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1470_right 0 0 3 7 (102330846047587) false = box27686_25_gram1518_left := by decide +kernel

def box27686_25_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1470_right 0 0 3 7 (102330846047587) true).map Grid.toRows)
def box27686_25_gram1518_right : Option (Grid 12) := box27686_25_gram1518_rightRows.map Grid.ofRows
theorem box27686_25_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1470_right 0 0 3 7 (102330846047587) true = box27686_25_gram1518_right := by decide +kernel

def box27686_25_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1518_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_25_gram1519_run0 : Option (Grid 12) := box27686_25_gram1519_run0Rows.map Grid.ofRows
theorem box27686_25_gram1519_run0_eq : (box27686_25_gram1518_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_25_gram1519_run0 := by decide +kernel

theorem box27686_25_gram1519_run : box27686_25_gram1518_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_25_gram1519_run0 :=
  box27686_25_gram1519_run0_eq

def box27686_25_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1519_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
def box27686_25_gram1519_left : Option (Grid 12) := box27686_25_gram1519_leftRows.map Grid.ofRows
theorem box27686_25_gram1519_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1519_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1519_left := by decide +kernel

def box27686_25_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1519_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
def box27686_25_gram1519_right : Option (Grid 12) := box27686_25_gram1519_rightRows.map Grid.ofRows
theorem box27686_25_gram1519_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1519_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1519_right := by decide +kernel

def box27686_25_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1518_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_25_gram1550_run0 : Option (Grid 12) := box27686_25_gram1550_run0Rows.map Grid.ofRows
theorem box27686_25_gram1550_run0_eq : (box27686_25_gram1518_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_25_gram1550_run0 := by decide +kernel

theorem box27686_25_gram1550_run : box27686_25_gram1518_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_25_gram1550_run0 :=
  box27686_25_gram1550_run0_eq

def box27686_25_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1550_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
def box27686_25_gram1550_left : Option (Grid 12) := box27686_25_gram1550_leftRows.map Grid.ofRows
theorem box27686_25_gram1550_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1550_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1550_left := by decide +kernel

def box27686_25_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1550_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
def box27686_25_gram1550_right : Option (Grid 12) := box27686_25_gram1550_rightRows.map Grid.ofRows
theorem box27686_25_gram1550_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1550_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1550_right := by decide +kernel

theorem box27686_25_gram1575_run : box27686_25_gram943_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram943_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram943_right

def box27686_25_gram1575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram943_right 0 0 3 7 (66910944753904) false).map Grid.toRows)
def box27686_25_gram1575_left : Option (Grid 12) := box27686_25_gram1575_leftRows.map Grid.ofRows
theorem box27686_25_gram1575_left_eq : splitChild? row27686Orientation.signs box27686_25_gram943_right 0 0 3 7 (66910944753904) false = box27686_25_gram1575_left := by decide +kernel

def box27686_25_gram1575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram943_right 0 0 3 7 (66910944753904) true).map Grid.toRows)
def box27686_25_gram1575_right : Option (Grid 12) := box27686_25_gram1575_rightRows.map Grid.ofRows
theorem box27686_25_gram1575_right_eq : splitChild? row27686Orientation.signs box27686_25_gram943_right 0 0 3 7 (66910944753904) true = box27686_25_gram1575_right := by decide +kernel

theorem box27686_25_gram1576_run : box27686_25_gram1575_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1575_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1575_left

def box27686_25_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1575_left 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram1576_left : Option (Grid 12) := box27686_25_gram1576_leftRows.map Grid.ofRows
theorem box27686_25_gram1576_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1575_left 0 0 1 7 (-72498875745469) false = box27686_25_gram1576_left := by decide +kernel

def box27686_25_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1575_left 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram1576_right : Option (Grid 12) := box27686_25_gram1576_rightRows.map Grid.ofRows
theorem box27686_25_gram1576_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1575_left 0 0 1 7 (-72498875745469) true = box27686_25_gram1576_right := by decide +kernel

theorem box27686_25_gram1577_run : box27686_25_gram1576_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1576_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1576_left

def box27686_25_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1576_left 0 0 1 10 (163226658534249) false).map Grid.toRows)
def box27686_25_gram1577_left : Option (Grid 12) := box27686_25_gram1577_leftRows.map Grid.ofRows
theorem box27686_25_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1576_left 0 0 1 10 (163226658534249) false = box27686_25_gram1577_left := by decide +kernel

def box27686_25_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1576_left 0 0 1 10 (163226658534249) true).map Grid.toRows)
def box27686_25_gram1577_right : Option (Grid 12) := box27686_25_gram1577_rightRows.map Grid.ofRows
theorem box27686_25_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1576_left 0 0 1 10 (163226658534249) true = box27686_25_gram1577_right := by decide +kernel

theorem box27686_25_gram1578_run : box27686_25_gram1577_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1577_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1577_left

def box27686_25_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1577_left 0 0 3 7 (43297677224781) false).map Grid.toRows)
def box27686_25_gram1578_left : Option (Grid 12) := box27686_25_gram1578_leftRows.map Grid.ofRows
theorem box27686_25_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1577_left 0 0 3 7 (43297677224781) false = box27686_25_gram1578_left := by decide +kernel

def box27686_25_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1577_left 0 0 3 7 (43297677224781) true).map Grid.toRows)
def box27686_25_gram1578_right : Option (Grid 12) := box27686_25_gram1578_rightRows.map Grid.ofRows
theorem box27686_25_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1577_left 0 0 3 7 (43297677224781) true = box27686_25_gram1578_right := by decide +kernel

theorem box27686_25_gram1579_run : box27686_25_gram1578_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1578_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1578_left

def box27686_25_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1578_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
def box27686_25_gram1579_left : Option (Grid 12) := box27686_25_gram1579_leftRows.map Grid.ofRows
theorem box27686_25_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1578_left 0 0 1 7 (-95180821442664) false = box27686_25_gram1579_left := by decide +kernel

def box27686_25_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1578_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
def box27686_25_gram1579_right : Option (Grid 12) := box27686_25_gram1579_rightRows.map Grid.ofRows
theorem box27686_25_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1578_left 0 0 1 7 (-95180821442664) true = box27686_25_gram1579_right := by decide +kernel

def box27686_25_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1579_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031))).map Grid.toRows)
def box27686_25_gram1580_run0 : Option (Grid 12) := box27686_25_gram1580_run0Rows.map Grid.ofRows
theorem box27686_25_gram1580_run0_eq : (box27686_25_gram1579_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031)) = box27686_25_gram1580_run0 := by decide +kernel

theorem box27686_25_gram1580_run : box27686_25_gram1579_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031) = box27686_25_gram1580_run0 :=
  box27686_25_gram1580_run0_eq

def box27686_25_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1580_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram1580_left : Option (Grid 12) := box27686_25_gram1580_leftRows.map Grid.ofRows
theorem box27686_25_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1580_run0 0 0 1 10 (140544712837054) false = box27686_25_gram1580_left := by decide +kernel

def box27686_25_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1580_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram1580_right : Option (Grid 12) := box27686_25_gram1580_rightRows.map Grid.ofRows
theorem box27686_25_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1580_run0 0 0 1 10 (140544712837054) true = box27686_25_gram1580_right := by decide +kernel

def box27686_25_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1580_right.bind (run row27686Orientation.signs 4 0x97a3a940a073a341))).map Grid.toRows)
def box27686_25_gram1592_run0 : Option (Grid 12) := box27686_25_gram1592_run0Rows.map Grid.ofRows
theorem box27686_25_gram1592_run0_eq : (box27686_25_gram1580_right.bind (run row27686Orientation.signs 4 0x97a3a940a073a341)) = box27686_25_gram1592_run0 := by decide +kernel

theorem box27686_25_gram1592_run : box27686_25_gram1580_right.bind (run row27686Orientation.signs 4 0x97a3a940a073a341) = box27686_25_gram1592_run0 :=
  box27686_25_gram1592_run0_eq

def box27686_25_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1592_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1592_left : Option (Grid 12) := box27686_25_gram1592_leftRows.map Grid.ofRows
theorem box27686_25_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1592_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1592_left := by decide +kernel

def box27686_25_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1592_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1592_right : Option (Grid 12) := box27686_25_gram1592_rightRows.map Grid.ofRows
theorem box27686_25_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1592_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1592_right := by decide +kernel

def box27686_25_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1579_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_25_gram1615_run0 : Option (Grid 12) := box27686_25_gram1615_run0Rows.map Grid.ofRows
theorem box27686_25_gram1615_run0_eq : (box27686_25_gram1579_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031)) = box27686_25_gram1615_run0 := by decide +kernel

theorem box27686_25_gram1615_run : box27686_25_gram1579_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031) = box27686_25_gram1615_run0 :=
  box27686_25_gram1615_run0_eq

def box27686_25_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram1615_left : Option (Grid 12) := box27686_25_gram1615_leftRows.map Grid.ofRows
theorem box27686_25_gram1615_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_run0 0 0 1 10 (140544712837054) false = box27686_25_gram1615_left := by decide +kernel

def box27686_25_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram1615_right : Option (Grid 12) := box27686_25_gram1615_rightRows.map Grid.ofRows
theorem box27686_25_gram1615_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_run0 0 0 1 10 (140544712837054) true = box27686_25_gram1615_right := by decide +kernel

theorem box27686_25_gram1639_run : box27686_25_gram1615_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1615_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1615_right

def box27686_25_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_right 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1639_left : Option (Grid 12) := box27686_25_gram1639_leftRows.map Grid.ofRows
theorem box27686_25_gram1639_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_right 0 0 3 7 (31491043460220) false = box27686_25_gram1639_left := by decide +kernel

def box27686_25_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_right 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1639_right : Option (Grid 12) := box27686_25_gram1639_rightRows.map Grid.ofRows
theorem box27686_25_gram1639_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_right 0 0 3 7 (31491043460220) true = box27686_25_gram1639_right := by decide +kernel

theorem box27686_25_gram1668_run : box27686_25_gram1578_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1578_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1578_right

def box27686_25_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1578_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
def box27686_25_gram1668_left : Option (Grid 12) := box27686_25_gram1668_leftRows.map Grid.ofRows
theorem box27686_25_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1578_right 0 0 1 7 (-95180821442664) false = box27686_25_gram1668_left := by decide +kernel

def box27686_25_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1578_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
def box27686_25_gram1668_right : Option (Grid 12) := box27686_25_gram1668_rightRows.map Grid.ofRows
theorem box27686_25_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1578_right 0 0 1 7 (-95180821442664) true = box27686_25_gram1668_right := by decide +kernel

def box27686_25_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1668_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
def box27686_25_gram1690_run0 : Option (Grid 12) := box27686_25_gram1690_run0Rows.map Grid.ofRows
theorem box27686_25_gram1690_run0_eq : (box27686_25_gram1668_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_25_gram1690_run0 := by decide +kernel

theorem box27686_25_gram1690_run : box27686_25_gram1668_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_25_gram1690_run0 :=
  box27686_25_gram1690_run0_eq

def box27686_25_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1690_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram1690_left : Option (Grid 12) := box27686_25_gram1690_leftRows.map Grid.ofRows
theorem box27686_25_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1690_run0 0 0 1 10 (140544712837054) false = box27686_25_gram1690_left := by decide +kernel

def box27686_25_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1690_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram1690_right : Option (Grid 12) := box27686_25_gram1690_rightRows.map Grid.ofRows
theorem box27686_25_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1690_run0 0 0 1 10 (140544712837054) true = box27686_25_gram1690_right := by decide +kernel

def box27686_25_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1690_right.bind (run row27686Orientation.signs 2 0x954154a1))).map Grid.toRows)
def box27686_25_gram1712_run0 : Option (Grid 12) := box27686_25_gram1712_run0Rows.map Grid.ofRows
theorem box27686_25_gram1712_run0_eq : (box27686_25_gram1690_right.bind (run row27686Orientation.signs 2 0x954154a1)) = box27686_25_gram1712_run0 := by decide +kernel

theorem box27686_25_gram1712_run : box27686_25_gram1690_right.bind (run row27686Orientation.signs 2 0x954154a1) = box27686_25_gram1712_run0 :=
  box27686_25_gram1712_run0_eq

def box27686_25_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1712_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram1712_left : Option (Grid 12) := box27686_25_gram1712_leftRows.map Grid.ofRows
theorem box27686_25_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1712_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1712_left := by decide +kernel

def box27686_25_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1712_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram1712_right : Option (Grid 12) := box27686_25_gram1712_rightRows.map Grid.ofRows
theorem box27686_25_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1712_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1712_right := by decide +kernel

def box27686_25_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1577_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_25_gram1743_run0 : Option (Grid 12) := box27686_25_gram1743_run0Rows.map Grid.ofRows
theorem box27686_25_gram1743_run0_eq : (box27686_25_gram1577_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_25_gram1743_run0 := by decide +kernel

theorem box27686_25_gram1743_run : box27686_25_gram1577_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_25_gram1743_run0 :=
  box27686_25_gram1743_run0_eq

def box27686_25_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1743_run0 0 0 3 7 (43297677224781) false).map Grid.toRows)
def box27686_25_gram1743_left : Option (Grid 12) := box27686_25_gram1743_leftRows.map Grid.ofRows
theorem box27686_25_gram1743_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1743_run0 0 0 3 7 (43297677224781) false = box27686_25_gram1743_left := by decide +kernel

def box27686_25_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1743_run0 0 0 3 7 (43297677224781) true).map Grid.toRows)
def box27686_25_gram1743_right : Option (Grid 12) := box27686_25_gram1743_rightRows.map Grid.ofRows
theorem box27686_25_gram1743_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1743_run0 0 0 3 7 (43297677224781) true = box27686_25_gram1743_right := by decide +kernel

theorem box27686_25_gram1778_run : box27686_25_gram1576_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1576_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1576_right

def box27686_25_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1576_right 0 0 1 10 (161800551534171) false).map Grid.toRows)
def box27686_25_gram1778_left : Option (Grid 12) := box27686_25_gram1778_leftRows.map Grid.ofRows
theorem box27686_25_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1576_right 0 0 1 10 (161800551534171) false = box27686_25_gram1778_left := by decide +kernel

def box27686_25_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1576_right 0 0 1 10 (161800551534171) true).map Grid.toRows)
def box27686_25_gram1778_right : Option (Grid 12) := box27686_25_gram1778_rightRows.map Grid.ofRows
theorem box27686_25_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1576_right 0 0 1 10 (161800551534171) true = box27686_25_gram1778_right := by decide +kernel

theorem box27686_25_gram1779_run : box27686_25_gram1778_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1778_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1778_left

def box27686_25_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1778_left 0 0 3 7 (43297677224781) false).map Grid.toRows)
def box27686_25_gram1779_left : Option (Grid 12) := box27686_25_gram1779_leftRows.map Grid.ofRows
theorem box27686_25_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1778_left 0 0 3 7 (43297677224781) false = box27686_25_gram1779_left := by decide +kernel

def box27686_25_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1778_left 0 0 3 7 (43297677224781) true).map Grid.toRows)
def box27686_25_gram1779_right : Option (Grid 12) := box27686_25_gram1779_rightRows.map Grid.ofRows
theorem box27686_25_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1778_left 0 0 3 7 (43297677224781) true = box27686_25_gram1779_right := by decide +kernel

def box27686_25_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1779_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_25_gram1780_run0 : Option (Grid 12) := box27686_25_gram1780_run0Rows.map Grid.ofRows
theorem box27686_25_gram1780_run0_eq : (box27686_25_gram1779_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1780_run0 := by decide +kernel

theorem box27686_25_gram1780_run : box27686_25_gram1779_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1780_run0 :=
  box27686_25_gram1780_run0_eq

def box27686_25_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1780_run0 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1780_left : Option (Grid 12) := box27686_25_gram1780_leftRows.map Grid.ofRows
theorem box27686_25_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1780_run0 0 0 1 7 (-49816930048274) false = box27686_25_gram1780_left := by decide +kernel

def box27686_25_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1780_run0 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1780_right : Option (Grid 12) := box27686_25_gram1780_rightRows.map Grid.ofRows
theorem box27686_25_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1780_run0 0 0 1 7 (-49816930048274) true = box27686_25_gram1780_right := by decide +kernel

def box27686_25_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1780_left.bind (run row27686Orientation.signs 2 0x9230a371))).map Grid.toRows)
def box27686_25_gram1781_run0 : Option (Grid 12) := box27686_25_gram1781_run0Rows.map Grid.ofRows
theorem box27686_25_gram1781_run0_eq : (box27686_25_gram1780_left.bind (run row27686Orientation.signs 2 0x9230a371)) = box27686_25_gram1781_run0 := by decide +kernel

theorem box27686_25_gram1781_run : box27686_25_gram1780_left.bind (run row27686Orientation.signs 2 0x9230a371) = box27686_25_gram1781_run0 :=
  box27686_25_gram1781_run0_eq

def box27686_25_gram1781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1781_run0 0 0 1 10 (139831659337015) false).map Grid.toRows)
def box27686_25_gram1781_left : Option (Grid 12) := box27686_25_gram1781_leftRows.map Grid.ofRows
theorem box27686_25_gram1781_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1781_run0 0 0 1 10 (139831659337015) false = box27686_25_gram1781_left := by decide +kernel

def box27686_25_gram1781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1781_run0 0 0 1 10 (139831659337015) true).map Grid.toRows)
def box27686_25_gram1781_right : Option (Grid 12) := box27686_25_gram1781_rightRows.map Grid.ofRows
theorem box27686_25_gram1781_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1781_run0 0 0 1 10 (139831659337015) true = box27686_25_gram1781_right := by decide +kernel

def box27686_25_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1781_left.bind (run row27686Orientation.signs 3 0x43a7a471a931))).map Grid.toRows)
def box27686_25_gram1782_run0 : Option (Grid 12) := box27686_25_gram1782_run0Rows.map Grid.ofRows
theorem box27686_25_gram1782_run0_eq : (box27686_25_gram1781_left.bind (run row27686Orientation.signs 3 0x43a7a471a931)) = box27686_25_gram1782_run0 := by decide +kernel

theorem box27686_25_gram1782_run : box27686_25_gram1781_left.bind (run row27686Orientation.signs 3 0x43a7a471a931) = box27686_25_gram1782_run0 :=
  box27686_25_gram1782_run0_eq

def box27686_25_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1782_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1782_left : Option (Grid 12) := box27686_25_gram1782_leftRows.map Grid.ofRows
theorem box27686_25_gram1782_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1782_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1782_left := by decide +kernel

def box27686_25_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1782_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1782_right : Option (Grid 12) := box27686_25_gram1782_rightRows.map Grid.ofRows
theorem box27686_25_gram1782_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1782_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1782_right := by decide +kernel

def box27686_25_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1782_left.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
def box27686_25_gram1783_run0 : Option (Grid 12) := box27686_25_gram1783_run0Rows.map Grid.ofRows
theorem box27686_25_gram1783_run0_eq : (box27686_25_gram1782_left.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_25_gram1783_run0 := by decide +kernel

theorem box27686_25_gram1783_run : box27686_25_gram1782_left.bind (run row27686Orientation.signs 2 0x21732130) = box27686_25_gram1783_run0 :=
  box27686_25_gram1783_run0_eq

def box27686_25_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1783_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
def box27686_25_gram1783_left : Option (Grid 12) := box27686_25_gram1783_leftRows.map Grid.ofRows
theorem box27686_25_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1783_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1783_left := by decide +kernel

def box27686_25_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1783_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
def box27686_25_gram1783_right : Option (Grid 12) := box27686_25_gram1783_rightRows.map Grid.ofRows
theorem box27686_25_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1783_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1783_right := by decide +kernel

def box27686_25_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1781_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931))).map Grid.toRows)
def box27686_25_gram1821_run0 : Option (Grid 12) := box27686_25_gram1821_run0Rows.map Grid.ofRows
theorem box27686_25_gram1821_run0_eq : (box27686_25_gram1781_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931)) = box27686_25_gram1821_run0 := by decide +kernel

theorem box27686_25_gram1821_run : box27686_25_gram1781_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931) = box27686_25_gram1821_run0 :=
  box27686_25_gram1821_run0_eq

def box27686_25_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1821_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1821_left : Option (Grid 12) := box27686_25_gram1821_leftRows.map Grid.ofRows
theorem box27686_25_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1821_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1821_left := by decide +kernel

def box27686_25_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1821_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1821_right : Option (Grid 12) := box27686_25_gram1821_rightRows.map Grid.ofRows
theorem box27686_25_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1821_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1821_right := by decide +kernel

def box27686_25_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1780_right.bind (run row27686Orientation.signs 17 0x217353712130321021306320321075a321735371213032102173607275a1a3717031))).map Grid.toRows)
def box27686_25_gram1844_run0 : Option (Grid 12) := box27686_25_gram1844_run0Rows.map Grid.ofRows
theorem box27686_25_gram1844_run0_eq : (box27686_25_gram1780_right.bind (run row27686Orientation.signs 17 0x217353712130321021306320321075a321735371213032102173607275a1a3717031)) = box27686_25_gram1844_run0 := by decide +kernel

theorem box27686_25_gram1844_run : box27686_25_gram1780_right.bind (run row27686Orientation.signs 17 0x217353712130321021306320321075a321735371213032102173607275a1a3717031) = box27686_25_gram1844_run0 :=
  box27686_25_gram1844_run0_eq

def box27686_25_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1844_run0 0 0 1 10 (139831659337015) false).map Grid.toRows)
def box27686_25_gram1844_left : Option (Grid 12) := box27686_25_gram1844_leftRows.map Grid.ofRows
theorem box27686_25_gram1844_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1844_run0 0 0 1 10 (139831659337015) false = box27686_25_gram1844_left := by decide +kernel

def box27686_25_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1844_run0 0 0 1 10 (139831659337015) true).map Grid.toRows)
def box27686_25_gram1844_right : Option (Grid 12) := box27686_25_gram1844_rightRows.map Grid.ofRows
theorem box27686_25_gram1844_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1844_run0 0 0 1 10 (139831659337015) true = box27686_25_gram1844_right := by decide +kernel

def box27686_25_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1844_left.bind (run row27686Orientation.signs 8 0x6152213032105273217375a1a4713210))).map Grid.toRows)
def box27686_25_gram1845_run0 : Option (Grid 12) := box27686_25_gram1845_run0Rows.map Grid.ofRows
theorem box27686_25_gram1845_run0_eq : (box27686_25_gram1844_left.bind (run row27686Orientation.signs 8 0x6152213032105273217375a1a4713210)) = box27686_25_gram1845_run0 := by decide +kernel

theorem box27686_25_gram1845_run : box27686_25_gram1844_left.bind (run row27686Orientation.signs 8 0x6152213032105273217375a1a4713210) = box27686_25_gram1845_run0 :=
  box27686_25_gram1845_run0_eq

def box27686_25_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1845_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
def box27686_25_gram1845_left : Option (Grid 12) := box27686_25_gram1845_leftRows.map Grid.ofRows
theorem box27686_25_gram1845_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1845_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1845_left := by decide +kernel

def box27686_25_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1845_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
def box27686_25_gram1845_right : Option (Grid 12) := box27686_25_gram1845_rightRows.map Grid.ofRows
theorem box27686_25_gram1845_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1845_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1845_right := by decide +kernel

theorem box27686_25_gram1891_run : box27686_25_gram1779_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1779_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1779_right

def box27686_25_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1779_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram1891_left : Option (Grid 12) := box27686_25_gram1891_leftRows.map Grid.ofRows
theorem box27686_25_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1779_right 0 0 1 7 (-49816930048274) false = box27686_25_gram1891_left := by decide +kernel

def box27686_25_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1779_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram1891_right : Option (Grid 12) := box27686_25_gram1891_rightRows.map Grid.ofRows
theorem box27686_25_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1779_right 0 0 1 7 (-49816930048274) true = box27686_25_gram1891_right := by decide +kernel

def box27686_25_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1891_left.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
def box27686_25_gram1892_run0 : Option (Grid 12) := box27686_25_gram1892_run0Rows.map Grid.ofRows
theorem box27686_25_gram1892_run0_eq : (box27686_25_gram1891_left.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_25_gram1892_run0 := by decide +kernel

theorem box27686_25_gram1892_run : box27686_25_gram1891_left.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_25_gram1892_run0 :=
  box27686_25_gram1892_run0_eq

def box27686_25_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1892_run0 0 0 1 10 (139831659337015) false).map Grid.toRows)
def box27686_25_gram1892_left : Option (Grid 12) := box27686_25_gram1892_leftRows.map Grid.ofRows
theorem box27686_25_gram1892_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1892_run0 0 0 1 10 (139831659337015) false = box27686_25_gram1892_left := by decide +kernel

def box27686_25_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1892_run0 0 0 1 10 (139831659337015) true).map Grid.toRows)
def box27686_25_gram1892_right : Option (Grid 12) := box27686_25_gram1892_rightRows.map Grid.ofRows
theorem box27686_25_gram1892_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1892_run0 0 0 1 10 (139831659337015) true = box27686_25_gram1892_right := by decide +kernel

def box27686_25_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1892_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_25_gram1893_run0 : Option (Grid 12) := box27686_25_gram1893_run0Rows.map Grid.ofRows
theorem box27686_25_gram1893_run0_eq : (box27686_25_gram1892_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_25_gram1893_run0 := by decide +kernel

theorem box27686_25_gram1893_run : box27686_25_gram1892_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_25_gram1893_run0 :=
  box27686_25_gram1893_run0_eq

def box27686_25_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1893_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram1893_left : Option (Grid 12) := box27686_25_gram1893_leftRows.map Grid.ofRows
theorem box27686_25_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1893_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1893_left := by decide +kernel

def box27686_25_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1893_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram1893_right : Option (Grid 12) := box27686_25_gram1893_rightRows.map Grid.ofRows
theorem box27686_25_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1893_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1893_right := by decide +kernel

def box27686_25_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1892_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram1924_run0 : Option (Grid 12) := box27686_25_gram1924_run0Rows.map Grid.ofRows
theorem box27686_25_gram1924_run0_eq : (box27686_25_gram1892_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram1924_run0 := by decide +kernel

theorem box27686_25_gram1924_run : box27686_25_gram1892_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram1924_run0 :=
  box27686_25_gram1924_run0_eq

def box27686_25_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1924_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram1924_left : Option (Grid 12) := box27686_25_gram1924_leftRows.map Grid.ofRows
theorem box27686_25_gram1924_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1924_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1924_left := by decide +kernel

def box27686_25_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1924_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram1924_right : Option (Grid 12) := box27686_25_gram1924_rightRows.map Grid.ofRows
theorem box27686_25_gram1924_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1924_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1924_right := by decide +kernel

def box27686_25_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1891_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_25_gram1961_run0 : Option (Grid 12) := box27686_25_gram1961_run0Rows.map Grid.ofRows
theorem box27686_25_gram1961_run0_eq : (box27686_25_gram1891_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1961_run0 := by decide +kernel

theorem box27686_25_gram1961_run : box27686_25_gram1891_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1961_run0 :=
  box27686_25_gram1961_run0_eq

def box27686_25_gram1961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1961_run0 0 0 1 10 (139831659337015) false).map Grid.toRows)
def box27686_25_gram1961_left : Option (Grid 12) := box27686_25_gram1961_leftRows.map Grid.ofRows
theorem box27686_25_gram1961_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1961_run0 0 0 1 10 (139831659337015) false = box27686_25_gram1961_left := by decide +kernel

def box27686_25_gram1961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1961_run0 0 0 1 10 (139831659337015) true).map Grid.toRows)
def box27686_25_gram1961_right : Option (Grid 12) := box27686_25_gram1961_rightRows.map Grid.ofRows
theorem box27686_25_gram1961_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1961_run0 0 0 1 10 (139831659337015) true = box27686_25_gram1961_right := by decide +kernel

def box27686_25_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1961_left.bind (run row27686Orientation.signs 3 0x75a1a4712130))).map Grid.toRows)
def box27686_25_gram1962_run0 : Option (Grid 12) := box27686_25_gram1962_run0Rows.map Grid.ofRows
theorem box27686_25_gram1962_run0_eq : (box27686_25_gram1961_left.bind (run row27686Orientation.signs 3 0x75a1a4712130)) = box27686_25_gram1962_run0 := by decide +kernel

theorem box27686_25_gram1962_run : box27686_25_gram1961_left.bind (run row27686Orientation.signs 3 0x75a1a4712130) = box27686_25_gram1962_run0 :=
  box27686_25_gram1962_run0_eq

def box27686_25_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1962_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram1962_left : Option (Grid 12) := box27686_25_gram1962_leftRows.map Grid.ofRows
theorem box27686_25_gram1962_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1962_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1962_left := by decide +kernel

def box27686_25_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1962_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram1962_right : Option (Grid 12) := box27686_25_gram1962_rightRows.map Grid.ofRows
theorem box27686_25_gram1962_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1962_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1962_right := by decide +kernel

def box27686_25_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1962_left.bind (run row27686Orientation.signs 8 0x52733210217363722130321021735371))).map Grid.toRows)
def box27686_25_gram1963_run0 : Option (Grid 12) := box27686_25_gram1963_run0Rows.map Grid.ofRows
theorem box27686_25_gram1963_run0_eq : (box27686_25_gram1962_left.bind (run row27686Orientation.signs 8 0x52733210217363722130321021735371)) = box27686_25_gram1963_run0 := by decide +kernel

theorem box27686_25_gram1963_run : box27686_25_gram1962_left.bind (run row27686Orientation.signs 8 0x52733210217363722130321021735371) = box27686_25_gram1963_run0 :=
  box27686_25_gram1963_run0_eq

def box27686_25_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1963_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
def box27686_25_gram1963_left : Option (Grid 12) := box27686_25_gram1963_leftRows.map Grid.ofRows
theorem box27686_25_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1963_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1963_left := by decide +kernel

def box27686_25_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1963_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
def box27686_25_gram1963_right : Option (Grid 12) := box27686_25_gram1963_rightRows.map Grid.ofRows
theorem box27686_25_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1963_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1963_right := by decide +kernel

def box27686_25_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1961_right.bind (run row27686Orientation.signs 6 0x5371a03175a154a1a471a371))).map Grid.toRows)
def box27686_25_gram2011_run0 : Option (Grid 12) := box27686_25_gram2011_run0Rows.map Grid.ofRows
theorem box27686_25_gram2011_run0_eq : (box27686_25_gram1961_right.bind (run row27686Orientation.signs 6 0x5371a03175a154a1a471a371)) = box27686_25_gram2011_run0 := by decide +kernel

theorem box27686_25_gram2011_run : box27686_25_gram1961_right.bind (run row27686Orientation.signs 6 0x5371a03175a154a1a471a371) = box27686_25_gram2011_run0 :=
  box27686_25_gram2011_run0_eq

def box27686_25_gram2011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2011_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
def box27686_25_gram2011_left : Option (Grid 12) := box27686_25_gram2011_leftRows.map Grid.ofRows
theorem box27686_25_gram2011_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2011_run0 0 0 3 7 (55104310989342) false = box27686_25_gram2011_left := by decide +kernel

def box27686_25_gram2011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2011_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
def box27686_25_gram2011_right : Option (Grid 12) := box27686_25_gram2011_rightRows.map Grid.ofRows
theorem box27686_25_gram2011_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2011_run0 0 0 3 7 (55104310989342) true = box27686_25_gram2011_right := by decide +kernel

theorem box27686_25_gram2045_run : box27686_25_gram1575_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1575_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1575_right

def box27686_25_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1575_right 0 0 1 7 (-72498875745469) false).map Grid.toRows)
def box27686_25_gram2045_left : Option (Grid 12) := box27686_25_gram2045_leftRows.map Grid.ofRows
theorem box27686_25_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1575_right 0 0 1 7 (-72498875745469) false = box27686_25_gram2045_left := by decide +kernel

def box27686_25_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1575_right 0 0 1 7 (-72498875745469) true).map Grid.toRows)
def box27686_25_gram2045_right : Option (Grid 12) := box27686_25_gram2045_rightRows.map Grid.ofRows
theorem box27686_25_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1575_right 0 0 1 7 (-72498875745469) true = box27686_25_gram2045_right := by decide +kernel

def box27686_25_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2045_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_25_gram2046_run0 : Option (Grid 12) := box27686_25_gram2046_run0Rows.map Grid.ofRows
theorem box27686_25_gram2046_run0_eq : (box27686_25_gram2045_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram2046_run0 := by decide +kernel

theorem box27686_25_gram2046_run : box27686_25_gram2045_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram2046_run0 :=
  box27686_25_gram2046_run0_eq

def box27686_25_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2046_run0 0 0 1 10 (163226658534249) false).map Grid.toRows)
def box27686_25_gram2046_left : Option (Grid 12) := box27686_25_gram2046_leftRows.map Grid.ofRows
theorem box27686_25_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2046_run0 0 0 1 10 (163226658534249) false = box27686_25_gram2046_left := by decide +kernel

def box27686_25_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2046_run0 0 0 1 10 (163226658534249) true).map Grid.toRows)
def box27686_25_gram2046_right : Option (Grid 12) := box27686_25_gram2046_rightRows.map Grid.ofRows
theorem box27686_25_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2046_run0 0 0 1 10 (163226658534249) true = box27686_25_gram2046_right := by decide +kernel

theorem box27686_25_gram2047_run : box27686_25_gram2046_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2046_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2046_left

def box27686_25_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2046_left 0 0 3 7 (90524212283026) false).map Grid.toRows)
def box27686_25_gram2047_left : Option (Grid 12) := box27686_25_gram2047_leftRows.map Grid.ofRows
theorem box27686_25_gram2047_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2046_left 0 0 3 7 (90524212283026) false = box27686_25_gram2047_left := by decide +kernel

def box27686_25_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2046_left 0 0 3 7 (90524212283026) true).map Grid.toRows)
def box27686_25_gram2047_right : Option (Grid 12) := box27686_25_gram2047_rightRows.map Grid.ofRows
theorem box27686_25_gram2047_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2046_left 0 0 3 7 (90524212283026) true = box27686_25_gram2047_right := by decide +kernel

theorem box27686_25_gram2048_run : box27686_25_gram2047_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2047_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2047_left

def box27686_25_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2047_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
def box27686_25_gram2048_left : Option (Grid 12) := box27686_25_gram2048_leftRows.map Grid.ofRows
theorem box27686_25_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2047_left 0 0 1 7 (-95180821442664) false = box27686_25_gram2048_left := by decide +kernel

def box27686_25_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2047_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
def box27686_25_gram2048_right : Option (Grid 12) := box27686_25_gram2048_rightRows.map Grid.ofRows
theorem box27686_25_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2047_left 0 0 1 7 (-95180821442664) true = box27686_25_gram2048_right := by decide +kernel

def box27686_25_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2048_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
def box27686_25_gram2050_run0 : Option (Grid 12) := box27686_25_gram2050_run0Rows.map Grid.ofRows
theorem box27686_25_gram2050_run0_eq : (box27686_25_gram2048_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_25_gram2050_run0 := by decide +kernel

theorem box27686_25_gram2050_run : box27686_25_gram2048_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_25_gram2050_run0 :=
  box27686_25_gram2050_run0_eq

def box27686_25_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2050_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram2050_left : Option (Grid 12) := box27686_25_gram2050_leftRows.map Grid.ofRows
theorem box27686_25_gram2050_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2050_run0 0 0 1 10 (140544712837054) false = box27686_25_gram2050_left := by decide +kernel

def box27686_25_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2050_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram2050_right : Option (Grid 12) := box27686_25_gram2050_rightRows.map Grid.ofRows
theorem box27686_25_gram2050_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2050_run0 0 0 1 10 (140544712837054) true = box27686_25_gram2050_right := by decide +kernel

theorem box27686_25_gram2099_run : box27686_25_gram2045_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2045_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2045_right

def box27686_25_gram2099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2045_right 0 0 1 10 (163226658534249) false).map Grid.toRows)
def box27686_25_gram2099_left : Option (Grid 12) := box27686_25_gram2099_leftRows.map Grid.ofRows
theorem box27686_25_gram2099_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2045_right 0 0 1 10 (163226658534249) false = box27686_25_gram2099_left := by decide +kernel

def box27686_25_gram2099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2045_right 0 0 1 10 (163226658534249) true).map Grid.toRows)
def box27686_25_gram2099_right : Option (Grid 12) := box27686_25_gram2099_rightRows.map Grid.ofRows
theorem box27686_25_gram2099_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2045_right 0 0 1 10 (163226658534249) true = box27686_25_gram2099_right := by decide +kernel

theorem box27686_25_gram2100_run : box27686_25_gram2099_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2099_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2099_left

def box27686_25_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2099_left 0 0 3 7 (90524212283026) false).map Grid.toRows)
def box27686_25_gram2100_left : Option (Grid 12) := box27686_25_gram2100_leftRows.map Grid.ofRows
theorem box27686_25_gram2100_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2099_left 0 0 3 7 (90524212283026) false = box27686_25_gram2100_left := by decide +kernel

def box27686_25_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2099_left 0 0 3 7 (90524212283026) true).map Grid.toRows)
def box27686_25_gram2100_right : Option (Grid 12) := box27686_25_gram2100_rightRows.map Grid.ofRows
theorem box27686_25_gram2100_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2099_left 0 0 3 7 (90524212283026) true = box27686_25_gram2100_right := by decide +kernel

theorem box27686_25_gram2101_run : box27686_25_gram2100_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2100_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2100_left

def box27686_25_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2100_left 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram2101_left : Option (Grid 12) := box27686_25_gram2101_leftRows.map Grid.ofRows
theorem box27686_25_gram2101_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2100_left 0 0 1 7 (-49816930048274) false = box27686_25_gram2101_left := by decide +kernel

def box27686_25_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2100_left 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram2101_right : Option (Grid 12) := box27686_25_gram2101_rightRows.map Grid.ofRows
theorem box27686_25_gram2101_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2100_left 0 0 1 7 (-49816930048274) true = box27686_25_gram2101_right := by decide +kernel

theorem box27686_25_gram2102_run : box27686_25_gram2101_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2101_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2101_left

def box27686_25_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2101_left 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram2102_left : Option (Grid 12) := box27686_25_gram2102_leftRows.map Grid.ofRows
theorem box27686_25_gram2102_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2101_left 0 0 1 10 (140544712837054) false = box27686_25_gram2102_left := by decide +kernel

def box27686_25_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2101_left 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram2102_right : Option (Grid 12) := box27686_25_gram2102_rightRows.map Grid.ofRows
theorem box27686_25_gram2102_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2101_left 0 0 1 10 (140544712837054) true = box27686_25_gram2102_right := by decide +kernel

def box27686_25_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2102_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram2103_run0 : Option (Grid 12) := box27686_25_gram2103_run0Rows.map Grid.ofRows
theorem box27686_25_gram2103_run0_eq : (box27686_25_gram2102_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2103_run0 := by decide +kernel

theorem box27686_25_gram2103_run : box27686_25_gram2102_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2103_run0 :=
  box27686_25_gram2103_run0_eq

def box27686_25_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2103_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram2103_left : Option (Grid 12) := box27686_25_gram2103_leftRows.map Grid.ofRows
theorem box27686_25_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2103_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2103_left := by decide +kernel

def box27686_25_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2103_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram2103_right : Option (Grid 12) := box27686_25_gram2103_rightRows.map Grid.ofRows
theorem box27686_25_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2103_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2103_right := by decide +kernel

def box27686_25_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2102_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram2146_run0 : Option (Grid 12) := box27686_25_gram2146_run0Rows.map Grid.ofRows
theorem box27686_25_gram2146_run0_eq : (box27686_25_gram2102_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2146_run0 := by decide +kernel

theorem box27686_25_gram2146_run : box27686_25_gram2102_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2146_run0 :=
  box27686_25_gram2146_run0_eq

def box27686_25_gram2146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2146_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram2146_left : Option (Grid 12) := box27686_25_gram2146_leftRows.map Grid.ofRows
theorem box27686_25_gram2146_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2146_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2146_left := by decide +kernel

def box27686_25_gram2146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2146_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram2146_right : Option (Grid 12) := box27686_25_gram2146_rightRows.map Grid.ofRows
theorem box27686_25_gram2146_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2146_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2146_right := by decide +kernel

def box27686_25_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2101_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_25_gram2177_run0 : Option (Grid 12) := box27686_25_gram2177_run0Rows.map Grid.ofRows
theorem box27686_25_gram2177_run0_eq : (box27686_25_gram2101_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram2177_run0 := by decide +kernel

theorem box27686_25_gram2177_run : box27686_25_gram2101_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram2177_run0 :=
  box27686_25_gram2177_run0_eq

def box27686_25_gram2177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2177_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram2177_left : Option (Grid 12) := box27686_25_gram2177_leftRows.map Grid.ofRows
theorem box27686_25_gram2177_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2177_run0 0 0 1 10 (140544712837054) false = box27686_25_gram2177_left := by decide +kernel

def box27686_25_gram2177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2177_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram2177_right : Option (Grid 12) := box27686_25_gram2177_rightRows.map Grid.ofRows
theorem box27686_25_gram2177_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2177_run0 0 0 1 10 (140544712837054) true = box27686_25_gram2177_right := by decide +kernel

def box27686_25_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2177_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram2178_run0 : Option (Grid 12) := box27686_25_gram2178_run0Rows.map Grid.ofRows
theorem box27686_25_gram2178_run0_eq : (box27686_25_gram2177_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2178_run0 := by decide +kernel

theorem box27686_25_gram2178_run : box27686_25_gram2177_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2178_run0 :=
  box27686_25_gram2178_run0_eq

def box27686_25_gram2178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2178_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
def box27686_25_gram2178_left : Option (Grid 12) := box27686_25_gram2178_leftRows.map Grid.ofRows
theorem box27686_25_gram2178_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2178_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2178_left := by decide +kernel

def box27686_25_gram2178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2178_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
def box27686_25_gram2178_right : Option (Grid 12) := box27686_25_gram2178_rightRows.map Grid.ofRows
theorem box27686_25_gram2178_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2178_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2178_right := by decide +kernel

theorem box27686_25_gram2220_run : box27686_25_gram2100_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2100_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2100_right

def box27686_25_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2100_right 0 0 1 7 (-49816930048274) false).map Grid.toRows)
def box27686_25_gram2220_left : Option (Grid 12) := box27686_25_gram2220_leftRows.map Grid.ofRows
theorem box27686_25_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2100_right 0 0 1 7 (-49816930048274) false = box27686_25_gram2220_left := by decide +kernel

def box27686_25_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2100_right 0 0 1 7 (-49816930048274) true).map Grid.toRows)
def box27686_25_gram2220_right : Option (Grid 12) := box27686_25_gram2220_rightRows.map Grid.ofRows
theorem box27686_25_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2100_right 0 0 1 7 (-49816930048274) true = box27686_25_gram2220_right := by decide +kernel

theorem box27686_25_gram2221_run : box27686_25_gram2220_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2220_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2220_left

def box27686_25_gram2221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2220_left 0 0 1 10 (140544712837054) false).map Grid.toRows)
def box27686_25_gram2221_left : Option (Grid 12) := box27686_25_gram2221_leftRows.map Grid.ofRows
theorem box27686_25_gram2221_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2220_left 0 0 1 10 (140544712837054) false = box27686_25_gram2221_left := by decide +kernel

def box27686_25_gram2221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2220_left 0 0 1 10 (140544712837054) true).map Grid.toRows)
def box27686_25_gram2221_right : Option (Grid 12) := box27686_25_gram2221_rightRows.map Grid.ofRows
theorem box27686_25_gram2221_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2220_left 0 0 1 10 (140544712837054) true = box27686_25_gram2221_right := by decide +kernel

def box27686_25_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram888_right.bind (run row27686Orientation.signs 4 0x9230321021303271))).map Grid.toRows)
def box27686_25_gram2292_run0 : Option (Grid 12) := box27686_25_gram2292_run0Rows.map Grid.ofRows
theorem box27686_25_gram2292_run0_eq : (box27686_25_gram888_right.bind (run row27686Orientation.signs 4 0x9230321021303271)) = box27686_25_gram2292_run0 := by decide +kernel

theorem box27686_25_gram2292_run : box27686_25_gram888_right.bind (run row27686Orientation.signs 4 0x9230321021303271) = box27686_25_gram2292_run0 :=
  box27686_25_gram2292_run0_eq

def box27686_25_gram2292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_run0 0 0 1 10 (117862767139859) false).map Grid.toRows)
def box27686_25_gram2292_left : Option (Grid 12) := box27686_25_gram2292_leftRows.map Grid.ofRows
theorem box27686_25_gram2292_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_run0 0 0 1 10 (117862767139859) false = box27686_25_gram2292_left := by decide +kernel

def box27686_25_gram2292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_run0 0 0 1 10 (117862767139859) true).map Grid.toRows)
def box27686_25_gram2292_right : Option (Grid 12) := box27686_25_gram2292_rightRows.map Grid.ofRows
theorem box27686_25_gram2292_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_run0 0 0 1 10 (117862767139859) true = box27686_25_gram2292_right := by decide +kernel

theorem box27686_25_gram2293_run : box27686_25_gram2292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2292_left

def box27686_25_gram2293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_left 0 0 1 7 (-79219120830613) false).map Grid.toRows)
def box27686_25_gram2293_left : Option (Grid 12) := box27686_25_gram2293_leftRows.map Grid.ofRows
theorem box27686_25_gram2293_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_left 0 0 1 7 (-79219120830613) false = box27686_25_gram2293_left := by decide +kernel

def box27686_25_gram2293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_left 0 0 1 7 (-79219120830613) true).map Grid.toRows)
def box27686_25_gram2293_right : Option (Grid 12) := box27686_25_gram2293_rightRows.map Grid.ofRows
theorem box27686_25_gram2293_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_left 0 0 1 7 (-79219120830613) true = box27686_25_gram2293_right := by decide +kernel

theorem box27686_25_gram2295_run : box27686_25_gram2293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2293_right

def box27686_25_gram2295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2293_right 0 0 3 7 (161364014870394) false).map Grid.toRows)
def box27686_25_gram2295_left : Option (Grid 12) := box27686_25_gram2295_leftRows.map Grid.ofRows
theorem box27686_25_gram2295_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2293_right 0 0 3 7 (161364014870394) false = box27686_25_gram2295_left := by decide +kernel

def box27686_25_gram2295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2293_right 0 0 3 7 (161364014870394) true).map Grid.toRows)
def box27686_25_gram2295_right : Option (Grid 12) := box27686_25_gram2295_rightRows.map Grid.ofRows
theorem box27686_25_gram2295_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2293_right 0 0 3 7 (161364014870394) true = box27686_25_gram2295_right := by decide +kernel

theorem box27686_25_gram2296_run : box27686_25_gram2295_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2295_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2295_left

def box27686_25_gram2296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2295_left 0 0 1 10 (72498875745468) false).map Grid.toRows)
def box27686_25_gram2296_left : Option (Grid 12) := box27686_25_gram2296_leftRows.map Grid.ofRows
theorem box27686_25_gram2296_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2295_left 0 0 1 10 (72498875745468) false = box27686_25_gram2296_left := by decide +kernel

def box27686_25_gram2296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2295_left 0 0 1 10 (72498875745468) true).map Grid.toRows)
def box27686_25_gram2296_right : Option (Grid 12) := box27686_25_gram2296_rightRows.map Grid.ofRows
theorem box27686_25_gram2296_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2295_left 0 0 1 10 (72498875745468) true = box27686_25_gram2296_right := by decide +kernel

def box27686_25_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2296_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_25_gram2308_run0 : Option (Grid 12) := box27686_25_gram2308_run0Rows.map Grid.ofRows
theorem box27686_25_gram2308_run0_eq : (box27686_25_gram2296_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_25_gram2308_run0 := by decide +kernel

theorem box27686_25_gram2308_run : box27686_25_gram2296_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_25_gram2308_run0 :=
  box27686_25_gram2308_run0_eq

def box27686_25_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2308_run0 0 0 1 7 (-53177052590846) false).map Grid.toRows)
def box27686_25_gram2308_left : Option (Grid 12) := box27686_25_gram2308_leftRows.map Grid.ofRows
theorem box27686_25_gram2308_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2308_run0 0 0 1 7 (-53177052590846) false = box27686_25_gram2308_left := by decide +kernel

def box27686_25_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2308_run0 0 0 1 7 (-53177052590846) true).map Grid.toRows)
def box27686_25_gram2308_right : Option (Grid 12) := box27686_25_gram2308_rightRows.map Grid.ofRows
theorem box27686_25_gram2308_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2308_run0 0 0 1 7 (-53177052590846) true = box27686_25_gram2308_right := by decide +kernel

def box27686_25_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2308_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_25_gram2314_run0 : Option (Grid 12) := box27686_25_gram2314_run0Rows.map Grid.ofRows
theorem box27686_25_gram2314_run0_eq : (box27686_25_gram2308_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2314_run0 := by decide +kernel

theorem box27686_25_gram2314_run : box27686_25_gram2308_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2314_run0 :=
  box27686_25_gram2314_run0_eq

def box27686_25_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2314_run0 0 0 3 7 (137750747341271) false).map Grid.toRows)
def box27686_25_gram2314_left : Option (Grid 12) := box27686_25_gram2314_leftRows.map Grid.ofRows
theorem box27686_25_gram2314_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2314_run0 0 0 3 7 (137750747341271) false = box27686_25_gram2314_left := by decide +kernel

def box27686_25_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2314_run0 0 0 3 7 (137750747341271) true).map Grid.toRows)
def box27686_25_gram2314_right : Option (Grid 12) := box27686_25_gram2314_rightRows.map Grid.ofRows
theorem box27686_25_gram2314_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2314_run0 0 0 3 7 (137750747341271) true = box27686_25_gram2314_right := by decide +kernel

def box27686_25_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2314_left.bind (run row27686Orientation.signs 2 0xa2737031))).map Grid.toRows)
def box27686_25_gram2315_run0 : Option (Grid 12) := box27686_25_gram2315_run0Rows.map Grid.ofRows
theorem box27686_25_gram2315_run0_eq : (box27686_25_gram2314_left.bind (run row27686Orientation.signs 2 0xa2737031)) = box27686_25_gram2315_run0 := by decide +kernel

theorem box27686_25_gram2315_run : box27686_25_gram2314_left.bind (run row27686Orientation.signs 2 0xa2737031) = box27686_25_gram2315_run0 :=
  box27686_25_gram2315_run0_eq

def box27686_25_gram2315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2315_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
def box27686_25_gram2315_left : Option (Grid 12) := box27686_25_gram2315_leftRows.map Grid.ofRows
theorem box27686_25_gram2315_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2315_run0 0 0 1 10 (95180821442663) false = box27686_25_gram2315_left := by decide +kernel

def box27686_25_gram2315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2315_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
def box27686_25_gram2315_right : Option (Grid 12) := box27686_25_gram2315_rightRows.map Grid.ofRows
theorem box27686_25_gram2315_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2315_run0 0 0 1 10 (95180821442663) true = box27686_25_gram2315_right := by decide +kernel

def box27686_25_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2315_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
def box27686_25_gram2316_run0 : Option (Grid 12) := box27686_25_gram2316_run0Rows.map Grid.ofRows
theorem box27686_25_gram2316_run0_eq : (box27686_25_gram2315_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_25_gram2316_run0 := by decide +kernel

theorem box27686_25_gram2316_run : box27686_25_gram2315_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_25_gram2316_run0 :=
  box27686_25_gram2316_run0_eq

def box27686_25_gram2316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2316_run0 0 0 1 7 (-40156018470962) false).map Grid.toRows)
def box27686_25_gram2316_left : Option (Grid 12) := box27686_25_gram2316_leftRows.map Grid.ofRows
theorem box27686_25_gram2316_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2316_run0 0 0 1 7 (-40156018470962) false = box27686_25_gram2316_left := by decide +kernel

def box27686_25_gram2316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2316_run0 0 0 1 7 (-40156018470962) true).map Grid.toRows)
def box27686_25_gram2316_right : Option (Grid 12) := box27686_25_gram2316_rightRows.map Grid.ofRows
theorem box27686_25_gram2316_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2316_run0 0 0 1 7 (-40156018470962) true = box27686_25_gram2316_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
