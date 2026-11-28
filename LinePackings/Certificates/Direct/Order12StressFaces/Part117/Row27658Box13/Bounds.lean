module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27658_13_start : Option (Grid 12) := box27658_13_startRows.map Grid.ofRows
theorem box27658_13_start_eq : (some (angleStart row27658Pattern row27658Cuts (208590549928640, 208959985835573))) = box27658_13_start := by decide +kernel

def box27658_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152))).map Grid.toRows)
def box27658_13_gram0_run0 : Option (Grid 12) := box27658_13_gram0_run0Rows.map Grid.ofRows
theorem box27658_13_gram0_run0_eq : (box27658_13_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152)) = box27658_13_gram0_run0 := by decide +kernel

theorem box27658_13_gram0_run : box27658_13_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152) = box27658_13_gram0_run0 :=
  box27658_13_gram0_run0_eq

def box27658_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram0_run0 0 0 1 7 (-115210183657350) false).map Grid.toRows)
def box27658_13_gram0_left : Option (Grid 12) := box27658_13_gram0_leftRows.map Grid.ofRows
theorem box27658_13_gram0_left_eq : splitChild? row27658Orientation.signs box27658_13_gram0_run0 0 0 1 7 (-115210183657350) false = box27658_13_gram0_left := by decide +kernel

def box27658_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram0_run0 0 0 1 7 (-115210183657350) true).map Grid.toRows)
def box27658_13_gram0_right : Option (Grid 12) := box27658_13_gram0_rightRows.map Grid.ofRows
theorem box27658_13_gram0_right_eq : splitChild? row27658Orientation.signs box27658_13_gram0_run0 0 0 1 7 (-115210183657350) true = box27658_13_gram0_right := by decide +kernel

def box27658_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram0_left.bind (run row27658Orientation.signs 11 0x97413210917373212130321071302130827132717041))).map Grid.toRows)
def box27658_13_gram1_run0 : Option (Grid 12) := box27658_13_gram1_run0Rows.map Grid.ofRows
theorem box27658_13_gram1_run0_eq : (box27658_13_gram0_left.bind (run row27658Orientation.signs 11 0x97413210917373212130321071302130827132717041)) = box27658_13_gram1_run0 := by decide +kernel

theorem box27658_13_gram1_run : box27658_13_gram0_left.bind (run row27658Orientation.signs 11 0x97413210917373212130321071302130827132717041) = box27658_13_gram1_run0 :=
  box27658_13_gram1_run0_eq

def box27658_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram1_run0 0 0 0 7 (82230852992226) false).map Grid.toRows)
def box27658_13_gram1_left : Option (Grid 12) := box27658_13_gram1_leftRows.map Grid.ofRows
theorem box27658_13_gram1_left_eq : splitChild? row27658Orientation.signs box27658_13_gram1_run0 0 0 0 7 (82230852992226) false = box27658_13_gram1_left := by decide +kernel

def box27658_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram1_run0 0 0 0 7 (82230852992226) true).map Grid.toRows)
def box27658_13_gram1_right : Option (Grid 12) := box27658_13_gram1_rightRows.map Grid.ofRows
theorem box27658_13_gram1_right_eq : splitChild? row27658Orientation.signs box27658_13_gram1_run0 0 0 0 7 (82230852992226) true = box27658_13_gram1_right := by decide +kernel

def box27658_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram1_left.bind (run row27658Orientation.signs 2 0x95749740))).map Grid.toRows)
def box27658_13_gram2_run0 : Option (Grid 12) := box27658_13_gram2_run0Rows.map Grid.ofRows
theorem box27658_13_gram2_run0_eq : (box27658_13_gram1_left.bind (run row27658Orientation.signs 2 0x95749740)) = box27658_13_gram2_run0 := by decide +kernel

theorem box27658_13_gram2_run : box27658_13_gram1_left.bind (run row27658Orientation.signs 2 0x95749740) = box27658_13_gram2_run0 :=
  box27658_13_gram2_run0_eq

def box27658_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram2_run0 0 0 0 7 (54956572547277) false).map Grid.toRows)
def box27658_13_gram2_left : Option (Grid 12) := box27658_13_gram2_leftRows.map Grid.ofRows
theorem box27658_13_gram2_left_eq : splitChild? row27658Orientation.signs box27658_13_gram2_run0 0 0 0 7 (54956572547277) false = box27658_13_gram2_left := by decide +kernel

def box27658_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram2_run0 0 0 0 7 (54956572547277) true).map Grid.toRows)
def box27658_13_gram2_right : Option (Grid 12) := box27658_13_gram2_rightRows.map Grid.ofRows
theorem box27658_13_gram2_right_eq : splitChild? row27658Orientation.signs box27658_13_gram2_run0 0 0 0 7 (54956572547277) true = box27658_13_gram2_right := by decide +kernel

theorem box27658_13_gram10_run : box27658_13_gram2_right.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram2_right :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram2_right

def box27658_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram2_right 0 0 0 7 (68593712769751) false).map Grid.toRows)
def box27658_13_gram10_left : Option (Grid 12) := box27658_13_gram10_leftRows.map Grid.ofRows
theorem box27658_13_gram10_left_eq : splitChild? row27658Orientation.signs box27658_13_gram2_right 0 0 0 7 (68593712769751) false = box27658_13_gram10_left := by decide +kernel

def box27658_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram2_right 0 0 0 7 (68593712769751) true).map Grid.toRows)
def box27658_13_gram10_right : Option (Grid 12) := box27658_13_gram10_rightRows.map Grid.ofRows
theorem box27658_13_gram10_right_eq : splitChild? row27658Orientation.signs box27658_13_gram2_right 0 0 0 7 (68593712769751) true = box27658_13_gram10_right := by decide +kernel

def box27658_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram10_left.bind (run row27658Orientation.signs 10 0x50212130b3845073865343713270974071307310))).map Grid.toRows)
def box27658_13_gram11_run0 : Option (Grid 12) := box27658_13_gram11_run0Rows.map Grid.ofRows
theorem box27658_13_gram11_run0_eq : (box27658_13_gram10_left.bind (run row27658Orientation.signs 10 0x50212130b3845073865343713270974071307310)) = box27658_13_gram11_run0 := by decide +kernel

theorem box27658_13_gram11_run : box27658_13_gram10_left.bind (run row27658Orientation.signs 10 0x50212130b3845073865343713270974071307310) = box27658_13_gram11_run0 :=
  box27658_13_gram11_run0_eq

def box27658_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram11_run0 0 0 1 7 (-126658327329366) false).map Grid.toRows)
def box27658_13_gram11_left : Option (Grid 12) := box27658_13_gram11_leftRows.map Grid.ofRows
theorem box27658_13_gram11_left_eq : splitChild? row27658Orientation.signs box27658_13_gram11_run0 0 0 1 7 (-126658327329366) false = box27658_13_gram11_left := by decide +kernel

def box27658_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram11_run0 0 0 1 7 (-126658327329366) true).map Grid.toRows)
def box27658_13_gram11_right : Option (Grid 12) := box27658_13_gram11_rightRows.map Grid.ofRows
theorem box27658_13_gram11_right_eq : splitChild? row27658Orientation.signs box27658_13_gram11_run0 0 0 1 7 (-126658327329366) true = box27658_13_gram11_right := by decide +kernel

theorem box27658_13_gram38_run : box27658_13_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram0_right

def box27658_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram0_right 0 0 0 7 (113807947509048) false).map Grid.toRows)
def box27658_13_gram38_left : Option (Grid 12) := box27658_13_gram38_leftRows.map Grid.ofRows
theorem box27658_13_gram38_left_eq : splitChild? row27658Orientation.signs box27658_13_gram0_right 0 0 0 7 (113807947509048) false = box27658_13_gram38_left := by decide +kernel

def box27658_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram0_right 0 0 0 7 (113807947509048) true).map Grid.toRows)
def box27658_13_gram38_right : Option (Grid 12) := box27658_13_gram38_rightRows.map Grid.ofRows
theorem box27658_13_gram38_right_eq : splitChild? row27658Orientation.signs box27658_13_gram0_right 0 0 0 7 (113807947509048) true = box27658_13_gram38_right := by decide +kernel

theorem box27658_13_gram39_run : box27658_13_gram38_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram38_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram38_left

def box27658_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram38_left 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27658_13_gram39_left : Option (Grid 12) := box27658_13_gram39_leftRows.map Grid.ofRows
theorem box27658_13_gram39_left_eq : splitChild? row27658Orientation.signs box27658_13_gram38_left 0 0 1 7 (-71446237879839) false = box27658_13_gram39_left := by decide +kernel

def box27658_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram38_left 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27658_13_gram39_right : Option (Grid 12) := box27658_13_gram39_rightRows.map Grid.ofRows
theorem box27658_13_gram39_right_eq : splitChild? row27658Orientation.signs box27658_13_gram38_left 0 0 1 7 (-71446237879839) true = box27658_13_gram39_right := by decide +kernel

theorem box27658_13_gram40_run : box27658_13_gram39_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram39_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram39_left

def box27658_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram39_left 0 0 0 7 (70745119805688) false).map Grid.toRows)
def box27658_13_gram40_left : Option (Grid 12) := box27658_13_gram40_leftRows.map Grid.ofRows
theorem box27658_13_gram40_left_eq : splitChild? row27658Orientation.signs box27658_13_gram39_left 0 0 0 7 (70745119805688) false = box27658_13_gram40_left := by decide +kernel

def box27658_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram39_left 0 0 0 7 (70745119805688) true).map Grid.toRows)
def box27658_13_gram40_right : Option (Grid 12) := box27658_13_gram40_rightRows.map Grid.ofRows
theorem box27658_13_gram40_right_eq : splitChild? row27658Orientation.signs box27658_13_gram39_left 0 0 0 7 (70745119805688) true = box27658_13_gram40_right := by decide +kernel

theorem box27658_13_gram54_run : box27658_13_gram40_right.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram40_right :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram40_right

def box27658_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram40_right 0 0 1 7 (-93328210768595) false).map Grid.toRows)
def box27658_13_gram54_left : Option (Grid 12) := box27658_13_gram54_leftRows.map Grid.ofRows
theorem box27658_13_gram54_left_eq : splitChild? row27658Orientation.signs box27658_13_gram40_right 0 0 1 7 (-93328210768595) false = box27658_13_gram54_left := by decide +kernel

def box27658_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram40_right 0 0 1 7 (-93328210768595) true).map Grid.toRows)
def box27658_13_gram54_right : Option (Grid 12) := box27658_13_gram54_rightRows.map Grid.ofRows
theorem box27658_13_gram54_right_eq : splitChild? row27658Orientation.signs box27658_13_gram40_right 0 0 1 7 (-93328210768595) true = box27658_13_gram54_right := by decide +kernel

def box27658_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram54_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_13_gram55_run0 : Option (Grid 12) := box27658_13_gram55_run0Rows.map Grid.ofRows
theorem box27658_13_gram55_run0_eq : (box27658_13_gram54_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_13_gram55_run0 := by decide +kernel

theorem box27658_13_gram55_run : box27658_13_gram54_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_13_gram55_run0 :=
  box27658_13_gram55_run0_eq

def box27658_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram55_run0 0 0 0 7 (92276533657368) false).map Grid.toRows)
def box27658_13_gram55_left : Option (Grid 12) := box27658_13_gram55_leftRows.map Grid.ofRows
theorem box27658_13_gram55_left_eq : splitChild? row27658Orientation.signs box27658_13_gram55_run0 0 0 0 7 (92276533657368) false = box27658_13_gram55_left := by decide +kernel

def box27658_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram55_run0 0 0 0 7 (92276533657368) true).map Grid.toRows)
def box27658_13_gram55_right : Option (Grid 12) := box27658_13_gram55_rightRows.map Grid.ofRows
theorem box27658_13_gram55_right_eq : splitChild? row27658Orientation.signs box27658_13_gram55_run0 0 0 0 7 (92276533657368) true = box27658_13_gram55_right := by decide +kernel

theorem box27658_13_gram56_run : box27658_13_gram55_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram55_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram55_left

def box27658_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram55_left 0 0 1 7 (-104269197212973) false).map Grid.toRows)
def box27658_13_gram56_left : Option (Grid 12) := box27658_13_gram56_leftRows.map Grid.ofRows
theorem box27658_13_gram56_left_eq : splitChild? row27658Orientation.signs box27658_13_gram55_left 0 0 1 7 (-104269197212973) false = box27658_13_gram56_left := by decide +kernel

def box27658_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram55_left 0 0 1 7 (-104269197212973) true).map Grid.toRows)
def box27658_13_gram56_right : Option (Grid 12) := box27658_13_gram56_rightRows.map Grid.ofRows
theorem box27658_13_gram56_right_eq : splitChild? row27658Orientation.signs box27658_13_gram55_left 0 0 1 7 (-104269197212973) true = box27658_13_gram56_right := by decide +kernel

def box27658_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram56_left.bind (run row27658Orientation.signs 3 0x547182718071))).map Grid.toRows)
def box27658_13_gram57_run0 : Option (Grid 12) := box27658_13_gram57_run0Rows.map Grid.ofRows
theorem box27658_13_gram57_run0_eq : (box27658_13_gram56_left.bind (run row27658Orientation.signs 3 0x547182718071)) = box27658_13_gram57_run0 := by decide +kernel

theorem box27658_13_gram57_run : box27658_13_gram56_left.bind (run row27658Orientation.signs 3 0x547182718071) = box27658_13_gram57_run0 :=
  box27658_13_gram57_run0_eq

def box27658_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram57_run0 0 0 0 7 (81510826731528) false).map Grid.toRows)
def box27658_13_gram57_left : Option (Grid 12) := box27658_13_gram57_leftRows.map Grid.ofRows
theorem box27658_13_gram57_left_eq : splitChild? row27658Orientation.signs box27658_13_gram57_run0 0 0 0 7 (81510826731528) false = box27658_13_gram57_left := by decide +kernel

def box27658_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram57_run0 0 0 0 7 (81510826731528) true).map Grid.toRows)
def box27658_13_gram57_right : Option (Grid 12) := box27658_13_gram57_rightRows.map Grid.ofRows
theorem box27658_13_gram57_right_eq : splitChild? row27658Orientation.signs box27658_13_gram57_run0 0 0 0 7 (81510826731528) true = box27658_13_gram57_right := by decide +kernel

def box27658_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram56_right.bind (run row27658Orientation.signs 2 0xa4515471))).map Grid.toRows)
def box27658_13_gram78_run0 : Option (Grid 12) := box27658_13_gram78_run0Rows.map Grid.ofRows
theorem box27658_13_gram78_run0_eq : (box27658_13_gram56_right.bind (run row27658Orientation.signs 2 0xa4515471)) = box27658_13_gram78_run0 := by decide +kernel

theorem box27658_13_gram78_run : box27658_13_gram56_right.bind (run row27658Orientation.signs 2 0xa4515471) = box27658_13_gram78_run0 :=
  box27658_13_gram78_run0_eq

def box27658_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram78_run0 0 0 0 7 (81510826731528) false).map Grid.toRows)
def box27658_13_gram78_left : Option (Grid 12) := box27658_13_gram78_leftRows.map Grid.ofRows
theorem box27658_13_gram78_left_eq : splitChild? row27658Orientation.signs box27658_13_gram78_run0 0 0 0 7 (81510826731528) false = box27658_13_gram78_left := by decide +kernel

def box27658_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram78_run0 0 0 0 7 (81510826731528) true).map Grid.toRows)
def box27658_13_gram78_right : Option (Grid 12) := box27658_13_gram78_rightRows.map Grid.ofRows
theorem box27658_13_gram78_right_eq : splitChild? row27658Orientation.signs box27658_13_gram78_run0 0 0 0 7 (81510826731528) true = box27658_13_gram78_right := by decide +kernel

def box27658_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram54_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_13_gram116_run0 : Option (Grid 12) := box27658_13_gram116_run0Rows.map Grid.ofRows
theorem box27658_13_gram116_run0_eq : (box27658_13_gram54_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_13_gram116_run0 := by decide +kernel

theorem box27658_13_gram116_run : box27658_13_gram54_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_13_gram116_run0 :=
  box27658_13_gram116_run0_eq

def box27658_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram116_run0 0 0 0 7 (92276533657368) false).map Grid.toRows)
def box27658_13_gram116_left : Option (Grid 12) := box27658_13_gram116_leftRows.map Grid.ofRows
theorem box27658_13_gram116_left_eq : splitChild? row27658Orientation.signs box27658_13_gram116_run0 0 0 0 7 (92276533657368) false = box27658_13_gram116_left := by decide +kernel

def box27658_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram116_run0 0 0 0 7 (92276533657368) true).map Grid.toRows)
def box27658_13_gram116_right : Option (Grid 12) := box27658_13_gram116_rightRows.map Grid.ofRows
theorem box27658_13_gram116_right_eq : splitChild? row27658Orientation.signs box27658_13_gram116_run0 0 0 0 7 (92276533657368) true = box27658_13_gram116_right := by decide +kernel

def box27658_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram116_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_13_gram136_run0 : Option (Grid 12) := box27658_13_gram136_run0Rows.map Grid.ofRows
theorem box27658_13_gram136_run0_eq : (box27658_13_gram116_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_13_gram136_run0 := by decide +kernel

theorem box27658_13_gram136_run : box27658_13_gram116_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_13_gram136_run0 :=
  box27658_13_gram136_run0_eq

def box27658_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram136_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
def box27658_13_gram136_left : Option (Grid 12) := box27658_13_gram136_leftRows.map Grid.ofRows
theorem box27658_13_gram136_left_eq : splitChild? row27658Orientation.signs box27658_13_gram136_run0 0 0 1 7 (-82387224324217) false = box27658_13_gram136_left := by decide +kernel

def box27658_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram136_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
def box27658_13_gram136_right : Option (Grid 12) := box27658_13_gram136_rightRows.map Grid.ofRows
theorem box27658_13_gram136_right_eq : splitChild? row27658Orientation.signs box27658_13_gram136_run0 0 0 1 7 (-82387224324217) true = box27658_13_gram136_right := by decide +kernel

def box27658_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram136_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
def box27658_13_gram137_run0 : Option (Grid 12) := box27658_13_gram137_run0Rows.map Grid.ofRows
theorem box27658_13_gram137_run0_eq : (box27658_13_gram136_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_13_gram137_run0 := by decide +kernel

theorem box27658_13_gram137_run : box27658_13_gram136_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_13_gram137_run0 :=
  box27658_13_gram137_run0_eq

def box27658_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram137_run0 0 0 0 7 (103042240583208) false).map Grid.toRows)
def box27658_13_gram137_left : Option (Grid 12) := box27658_13_gram137_leftRows.map Grid.ofRows
theorem box27658_13_gram137_left_eq : splitChild? row27658Orientation.signs box27658_13_gram137_run0 0 0 0 7 (103042240583208) false = box27658_13_gram137_left := by decide +kernel

def box27658_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram137_run0 0 0 0 7 (103042240583208) true).map Grid.toRows)
def box27658_13_gram137_right : Option (Grid 12) := box27658_13_gram137_rightRows.map Grid.ofRows
theorem box27658_13_gram137_right_eq : splitChild? row27658Orientation.signs box27658_13_gram137_run0 0 0 0 7 (103042240583208) true = box27658_13_gram137_right := by decide +kernel

theorem box27658_13_gram176_run : box27658_13_gram38_right.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram38_right :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram38_right

def box27658_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram38_right 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27658_13_gram176_left : Option (Grid 12) := box27658_13_gram176_leftRows.map Grid.ofRows
theorem box27658_13_gram176_left_eq : splitChild? row27658Orientation.signs box27658_13_gram38_right 0 0 1 7 (-71446237879839) false = box27658_13_gram176_left := by decide +kernel

def box27658_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram38_right 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27658_13_gram176_right : Option (Grid 12) := box27658_13_gram176_rightRows.map Grid.ofRows
theorem box27658_13_gram176_right_eq : splitChild? row27658Orientation.signs box27658_13_gram38_right 0 0 1 7 (-71446237879839) true = box27658_13_gram176_right := by decide +kernel

def box27658_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram176_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_13_gram177_run0 : Option (Grid 12) := box27658_13_gram177_run0Rows.map Grid.ofRows
theorem box27658_13_gram177_run0_eq : (box27658_13_gram176_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_13_gram177_run0 := by decide +kernel

theorem box27658_13_gram177_run : box27658_13_gram176_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_13_gram177_run0 :=
  box27658_13_gram177_run0_eq

def box27658_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram177_run0 0 0 0 7 (155578516411671) false).map Grid.toRows)
def box27658_13_gram177_left : Option (Grid 12) := box27658_13_gram177_leftRows.map Grid.ofRows
theorem box27658_13_gram177_left_eq : splitChild? row27658Orientation.signs box27658_13_gram177_run0 0 0 0 7 (155578516411671) false = box27658_13_gram177_left := by decide +kernel

def box27658_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram177_run0 0 0 0 7 (155578516411671) true).map Grid.toRows)
def box27658_13_gram177_right : Option (Grid 12) := box27658_13_gram177_rightRows.map Grid.ofRows
theorem box27658_13_gram177_right_eq : splitChild? row27658Orientation.signs box27658_13_gram177_run0 0 0 0 7 (155578516411671) true = box27658_13_gram177_right := by decide +kernel

theorem box27658_13_gram178_run : box27658_13_gram177_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram177_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram177_left

def box27658_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram177_left 0 0 0 7 (134693231960359) false).map Grid.toRows)
def box27658_13_gram178_left : Option (Grid 12) := box27658_13_gram178_leftRows.map Grid.ofRows
theorem box27658_13_gram178_left_eq : splitChild? row27658Orientation.signs box27658_13_gram177_left 0 0 0 7 (134693231960359) false = box27658_13_gram178_left := by decide +kernel

def box27658_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram177_left 0 0 0 7 (134693231960359) true).map Grid.toRows)
def box27658_13_gram178_right : Option (Grid 12) := box27658_13_gram178_rightRows.map Grid.ofRows
theorem box27658_13_gram178_right_eq : splitChild? row27658Orientation.signs box27658_13_gram177_left 0 0 0 7 (134693231960359) true = box27658_13_gram178_right := by decide +kernel

theorem box27658_13_gram179_run : box27658_13_gram178_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram178_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram178_left

def box27658_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram178_left 0 0 1 7 (-87837509645920) false).map Grid.toRows)
def box27658_13_gram179_left : Option (Grid 12) := box27658_13_gram179_leftRows.map Grid.ofRows
theorem box27658_13_gram179_left_eq : splitChild? row27658Orientation.signs box27658_13_gram178_left 0 0 1 7 (-87837509645920) false = box27658_13_gram179_left := by decide +kernel

def box27658_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram178_left 0 0 1 7 (-87837509645920) true).map Grid.toRows)
def box27658_13_gram179_right : Option (Grid 12) := box27658_13_gram179_rightRows.map Grid.ofRows
theorem box27658_13_gram179_right_eq : splitChild? row27658Orientation.signs box27658_13_gram178_left 0 0 1 7 (-87837509645920) true = box27658_13_gram179_right := by decide +kernel

def box27658_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram179_right.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
def box27658_13_gram181_run0 : Option (Grid 12) := box27658_13_gram181_run0Rows.map Grid.ofRows
theorem box27658_13_gram181_run0_eq : (box27658_13_gram179_right.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_13_gram181_run0 := by decide +kernel

theorem box27658_13_gram181_run : box27658_13_gram179_right.bind (run row27658Orientation.signs 2 0x43505071) = box27658_13_gram181_run0 :=
  box27658_13_gram181_run0_eq

def box27658_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram181_run0 0 0 0 7 (124250589734703) false).map Grid.toRows)
def box27658_13_gram181_left : Option (Grid 12) := box27658_13_gram181_leftRows.map Grid.ofRows
theorem box27658_13_gram181_left_eq : splitChild? row27658Orientation.signs box27658_13_gram181_run0 0 0 0 7 (124250589734703) false = box27658_13_gram181_left := by decide +kernel

def box27658_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram181_run0 0 0 0 7 (124250589734703) true).map Grid.toRows)
def box27658_13_gram181_right : Option (Grid 12) := box27658_13_gram181_rightRows.map Grid.ofRows
theorem box27658_13_gram181_right_eq : splitChild? row27658Orientation.signs box27658_13_gram181_run0 0 0 0 7 (124250589734703) true = box27658_13_gram181_right := by decide +kernel

theorem box27658_13_gram182_run : box27658_13_gram181_left.bind (run row27658Orientation.signs 0 0x0) = box27658_13_gram181_left :=
  run_from_zero row27658Orientation.signs 0 box27658_13_gram181_left

def box27658_13_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram181_left 0 0 1 7 (-79641873762880) false).map Grid.toRows)
def box27658_13_gram182_left : Option (Grid 12) := box27658_13_gram182_leftRows.map Grid.ofRows
theorem box27658_13_gram182_left_eq : splitChild? row27658Orientation.signs box27658_13_gram181_left 0 0 1 7 (-79641873762880) false = box27658_13_gram182_left := by decide +kernel

def box27658_13_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram181_left 0 0 1 7 (-79641873762880) true).map Grid.toRows)
def box27658_13_gram182_right : Option (Grid 12) := box27658_13_gram182_rightRows.map Grid.ofRows
theorem box27658_13_gram182_right_eq : splitChild? row27658Orientation.signs box27658_13_gram181_left 0 0 1 7 (-79641873762880) true = box27658_13_gram182_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
