module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box26365_13_start : Option (Grid 12) := box26365_13_startRows.map Grid.ofRows
theorem box26365_13_start_eq : (some (angleStart row26365Pattern row26365Cuts (208590549928640, 208959985835573))) = box26365_13_start := by decide +kernel

def box26365_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_start.bind (run row26365Orientation.signs 9 0x9640a39454939043b3826081526180618531))).map Grid.toRows)
def box26365_13_gram0_run0 : Option (Grid 12) := box26365_13_gram0_run0Rows.map Grid.ofRows
theorem box26365_13_gram0_run0_eq : (box26365_13_start.bind (run row26365Orientation.signs 9 0x9640a39454939043b3826081526180618531)) = box26365_13_gram0_run0 := by decide +kernel

theorem box26365_13_gram0_run : box26365_13_start.bind (run row26365Orientation.signs 9 0x9640a39454939043b3826081526180618531) = box26365_13_gram0_run0 :=
  box26365_13_gram0_run0_eq

def box26365_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_run0 0 0 2 9 (-118321138968951) false).map Grid.toRows)
def box26365_13_gram0_left : Option (Grid 12) := box26365_13_gram0_leftRows.map Grid.ofRows
theorem box26365_13_gram0_left_eq : splitChild? row26365Orientation.signs box26365_13_gram0_run0 0 0 2 9 (-118321138968951) false = box26365_13_gram0_left := by decide +kernel

def box26365_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_run0 0 0 2 9 (-118321138968951) true).map Grid.toRows)
def box26365_13_gram0_right : Option (Grid 12) := box26365_13_gram0_rightRows.map Grid.ofRows
theorem box26365_13_gram0_right_eq : splitChild? row26365Orientation.signs box26365_13_gram0_run0 0 0 2 9 (-118321138968951) true = box26365_13_gram0_right := by decide +kernel

theorem box26365_13_gram1_run : box26365_13_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram0_left

def box26365_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_left 0 0 2 4 (-107038083227613) false).map Grid.toRows)
def box26365_13_gram1_left : Option (Grid 12) := box26365_13_gram1_leftRows.map Grid.ofRows
theorem box26365_13_gram1_left_eq : splitChild? row26365Orientation.signs box26365_13_gram0_left 0 0 2 4 (-107038083227613) false = box26365_13_gram1_left := by decide +kernel

def box26365_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_left 0 0 2 4 (-107038083227613) true).map Grid.toRows)
def box26365_13_gram1_right : Option (Grid 12) := box26365_13_gram1_rightRows.map Grid.ofRows
theorem box26365_13_gram1_right_eq : splitChild? row26365Orientation.signs box26365_13_gram0_left 0 0 2 4 (-107038083227613) true = box26365_13_gram1_right := by decide +kernel

def box26365_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_13_gram2_run0 : Option (Grid 12) := box26365_13_gram2_run0Rows.map Grid.ofRows
theorem box26365_13_gram2_run0_eq : (box26365_13_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_13_gram2_run0 := by decide +kernel

theorem box26365_13_gram2_run : box26365_13_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_13_gram2_run0 :=
  box26365_13_gram2_run0_eq

def box26365_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_run0 0 0 2 9 (-163640562402262) false).map Grid.toRows)
def box26365_13_gram2_left : Option (Grid 12) := box26365_13_gram2_leftRows.map Grid.ofRows
theorem box26365_13_gram2_left_eq : splitChild? row26365Orientation.signs box26365_13_gram2_run0 0 0 2 9 (-163640562402262) false = box26365_13_gram2_left := by decide +kernel

def box26365_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_run0 0 0 2 9 (-163640562402262) true).map Grid.toRows)
def box26365_13_gram2_right : Option (Grid 12) := box26365_13_gram2_rightRows.map Grid.ofRows
theorem box26365_13_gram2_right_eq : splitChild? row26365Orientation.signs box26365_13_gram2_run0 0 0 2 9 (-163640562402262) true = box26365_13_gram2_right := by decide +kernel

theorem box26365_13_gram3_run : box26365_13_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram2_left

def box26365_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_left 0 0 2 4 (-137760586869236) false).map Grid.toRows)
def box26365_13_gram3_left : Option (Grid 12) := box26365_13_gram3_leftRows.map Grid.ofRows
theorem box26365_13_gram3_left_eq : splitChild? row26365Orientation.signs box26365_13_gram2_left 0 0 2 4 (-137760586869236) false = box26365_13_gram3_left := by decide +kernel

def box26365_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_left 0 0 2 4 (-137760586869236) true).map Grid.toRows)
def box26365_13_gram3_right : Option (Grid 12) := box26365_13_gram3_rightRows.map Grid.ofRows
theorem box26365_13_gram3_right_eq : splitChild? row26365Orientation.signs box26365_13_gram2_left 0 0 2 4 (-137760586869236) true = box26365_13_gram3_right := by decide +kernel

theorem box26365_13_gram5_run : box26365_13_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram3_right

def box26365_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram3_right 0 0 2 9 (-186300274118918) false).map Grid.toRows)
def box26365_13_gram5_left : Option (Grid 12) := box26365_13_gram5_leftRows.map Grid.ofRows
theorem box26365_13_gram5_left_eq : splitChild? row26365Orientation.signs box26365_13_gram3_right 0 0 2 9 (-186300274118918) false = box26365_13_gram5_left := by decide +kernel

def box26365_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram3_right 0 0 2 9 (-186300274118918) true).map Grid.toRows)
def box26365_13_gram5_right : Option (Grid 12) := box26365_13_gram5_rightRows.map Grid.ofRows
theorem box26365_13_gram5_right_eq : splitChild? row26365Orientation.signs box26365_13_gram3_right 0 0 2 9 (-186300274118918) true = box26365_13_gram5_right := by decide +kernel

theorem box26365_13_gram23_run : box26365_13_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram5_right

def box26365_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram5_right 0 0 2 4 (-122399335048425) false).map Grid.toRows)
def box26365_13_gram23_left : Option (Grid 12) := box26365_13_gram23_leftRows.map Grid.ofRows
theorem box26365_13_gram23_left_eq : splitChild? row26365Orientation.signs box26365_13_gram5_right 0 0 2 4 (-122399335048425) false = box26365_13_gram23_left := by decide +kernel

def box26365_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram5_right 0 0 2 4 (-122399335048425) true).map Grid.toRows)
def box26365_13_gram23_right : Option (Grid 12) := box26365_13_gram23_rightRows.map Grid.ofRows
theorem box26365_13_gram23_right_eq : splitChild? row26365Orientation.signs box26365_13_gram5_right 0 0 2 4 (-122399335048425) true = box26365_13_gram23_right := by decide +kernel

theorem box26365_13_gram54_run : box26365_13_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram2_right

def box26365_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_right 0 0 2 4 (-137760586869236) false).map Grid.toRows)
def box26365_13_gram54_left : Option (Grid 12) := box26365_13_gram54_leftRows.map Grid.ofRows
theorem box26365_13_gram54_left_eq : splitChild? row26365Orientation.signs box26365_13_gram2_right 0 0 2 4 (-137760586869236) false = box26365_13_gram54_left := by decide +kernel

def box26365_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram2_right 0 0 2 4 (-137760586869236) true).map Grid.toRows)
def box26365_13_gram54_right : Option (Grid 12) := box26365_13_gram54_rightRows.map Grid.ofRows
theorem box26365_13_gram54_right_eq : splitChild? row26365Orientation.signs box26365_13_gram2_right 0 0 2 4 (-137760586869236) true = box26365_13_gram54_right := by decide +kernel

theorem box26365_13_gram56_run : box26365_13_gram54_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram54_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram54_right

def box26365_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram54_right 0 0 2 9 (-140980850685607) false).map Grid.toRows)
def box26365_13_gram56_left : Option (Grid 12) := box26365_13_gram56_leftRows.map Grid.ofRows
theorem box26365_13_gram56_left_eq : splitChild? row26365Orientation.signs box26365_13_gram54_right 0 0 2 9 (-140980850685607) false = box26365_13_gram56_left := by decide +kernel

def box26365_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram54_right 0 0 2 9 (-140980850685607) true).map Grid.toRows)
def box26365_13_gram56_right : Option (Grid 12) := box26365_13_gram56_rightRows.map Grid.ofRows
theorem box26365_13_gram56_right_eq : splitChild? row26365Orientation.signs box26365_13_gram54_right 0 0 2 9 (-140980850685607) true = box26365_13_gram56_right := by decide +kernel

def box26365_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram56_left.bind (run row26365Orientation.signs 2 0xa297a165))).map Grid.toRows)
def box26365_13_gram57_run0 : Option (Grid 12) := box26365_13_gram57_run0Rows.map Grid.ofRows
theorem box26365_13_gram57_run0_eq : (box26365_13_gram56_left.bind (run row26365Orientation.signs 2 0xa297a165)) = box26365_13_gram57_run0 := by decide +kernel

theorem box26365_13_gram57_run : box26365_13_gram56_left.bind (run row26365Orientation.signs 2 0xa297a165) = box26365_13_gram57_run0 :=
  box26365_13_gram57_run0_eq

def box26365_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram57_run0 0 0 2 4 (-122399335048425) false).map Grid.toRows)
def box26365_13_gram57_left : Option (Grid 12) := box26365_13_gram57_leftRows.map Grid.ofRows
theorem box26365_13_gram57_left_eq : splitChild? row26365Orientation.signs box26365_13_gram57_run0 0 0 2 4 (-122399335048425) false = box26365_13_gram57_left := by decide +kernel

def box26365_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram57_run0 0 0 2 4 (-122399335048425) true).map Grid.toRows)
def box26365_13_gram57_right : Option (Grid 12) := box26365_13_gram57_rightRows.map Grid.ofRows
theorem box26365_13_gram57_right_eq : splitChild? row26365Orientation.signs box26365_13_gram57_run0 0 0 2 4 (-122399335048425) true = box26365_13_gram57_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
