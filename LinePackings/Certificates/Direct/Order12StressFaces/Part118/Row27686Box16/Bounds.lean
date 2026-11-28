module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_16_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206743370393976, 206928088347442)))).map Grid.toRows)
def box27686_16_start : Option (Grid 12) := box27686_16_startRows.map Grid.ofRows
theorem box27686_16_start_eq : (some (angleStart row27686Pattern row27686Cuts (206743370393976, 206928088347442))) = box27686_16_start := by decide +kernel

def box27686_16_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_16_gram0_run0 : Option (Grid 12) := box27686_16_gram0_run0Rows.map Grid.ofRows
theorem box27686_16_gram0_run0_eq : (box27686_16_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_16_gram0_run0 := by decide +kernel

theorem box27686_16_gram0_run : box27686_16_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_16_gram0_run0 :=
  box27686_16_gram0_run0_eq

def box27686_16_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_run0 0 0 3 7 (15928677921095) false).map Grid.toRows)
def box27686_16_gram0_left : Option (Grid 12) := box27686_16_gram0_leftRows.map Grid.ofRows
theorem box27686_16_gram0_left_eq : splitChild? row27686Orientation.signs box27686_16_gram0_run0 0 0 3 7 (15928677921095) false = box27686_16_gram0_left := by decide +kernel

def box27686_16_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_run0 0 0 3 7 (15928677921095) true).map Grid.toRows)
def box27686_16_gram0_right : Option (Grid 12) := box27686_16_gram0_rightRows.map Grid.ofRows
theorem box27686_16_gram0_right_eq : splitChild? row27686Orientation.signs box27686_16_gram0_run0 0 0 3 7 (15928677921095) true = box27686_16_gram0_right := by decide +kernel

theorem box27686_16_gram1_run : box27686_16_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram0_left

def box27686_16_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_left 0 0 3 7 (-79571027292078) false).map Grid.toRows)
def box27686_16_gram1_left : Option (Grid 12) := box27686_16_gram1_leftRows.map Grid.ofRows
theorem box27686_16_gram1_left_eq : splitChild? row27686Orientation.signs box27686_16_gram0_left 0 0 3 7 (-79571027292078) false = box27686_16_gram1_left := by decide +kernel

def box27686_16_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_left 0 0 3 7 (-79571027292078) true).map Grid.toRows)
def box27686_16_gram1_right : Option (Grid 12) := box27686_16_gram1_rightRows.map Grid.ofRows
theorem box27686_16_gram1_right_eq : splitChild? row27686Orientation.signs box27686_16_gram0_left 0 0 3 7 (-79571027292078) true = box27686_16_gram1_right := by decide +kernel

theorem box27686_16_gram21_run : box27686_16_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1_right

def box27686_16_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1_right 0 0 1 7 (-114579561372767) false).map Grid.toRows)
def box27686_16_gram21_left : Option (Grid 12) := box27686_16_gram21_leftRows.map Grid.ofRows
theorem box27686_16_gram21_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1_right 0 0 1 7 (-114579561372767) false = box27686_16_gram21_left := by decide +kernel

def box27686_16_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1_right 0 0 1 7 (-114579561372767) true).map Grid.toRows)
def box27686_16_gram21_right : Option (Grid 12) := box27686_16_gram21_rightRows.map Grid.ofRows
theorem box27686_16_gram21_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1_right 0 0 1 7 (-114579561372767) true = box27686_16_gram21_right := by decide +kernel

def box27686_16_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_16_gram22_run0 : Option (Grid 12) := box27686_16_gram22_run0Rows.map Grid.ofRows
theorem box27686_16_gram22_run0_eq : (box27686_16_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_16_gram22_run0 := by decide +kernel

theorem box27686_16_gram22_run : box27686_16_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_16_gram22_run0 :=
  box27686_16_gram22_run0_eq

def box27686_16_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_run0 0 0 1 10 (114579561372767) false).map Grid.toRows)
def box27686_16_gram22_left : Option (Grid 12) := box27686_16_gram22_leftRows.map Grid.ofRows
theorem box27686_16_gram22_left_eq : splitChild? row27686Orientation.signs box27686_16_gram22_run0 0 0 1 10 (114579561372767) false = box27686_16_gram22_left := by decide +kernel

def box27686_16_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_run0 0 0 1 10 (114579561372767) true).map Grid.toRows)
def box27686_16_gram22_right : Option (Grid 12) := box27686_16_gram22_rightRows.map Grid.ofRows
theorem box27686_16_gram22_right_eq : splitChild? row27686Orientation.signs box27686_16_gram22_run0 0 0 1 10 (114579561372767) true = box27686_16_gram22_right := by decide +kernel

theorem box27686_16_gram98_run : box27686_16_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram22_right

def box27686_16_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_right 0 0 3 7 (-31821174685492) false).map Grid.toRows)
def box27686_16_gram98_left : Option (Grid 12) := box27686_16_gram98_leftRows.map Grid.ofRows
theorem box27686_16_gram98_left_eq : splitChild? row27686Orientation.signs box27686_16_gram22_right 0 0 3 7 (-31821174685492) false = box27686_16_gram98_left := by decide +kernel

def box27686_16_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_right 0 0 3 7 (-31821174685492) true).map Grid.toRows)
def box27686_16_gram98_right : Option (Grid 12) := box27686_16_gram98_rightRows.map Grid.ofRows
theorem box27686_16_gram98_right_eq : splitChild? row27686Orientation.signs box27686_16_gram22_right 0 0 3 7 (-31821174685492) true = box27686_16_gram98_right := by decide +kernel

theorem box27686_16_gram122_run : box27686_16_gram98_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram98_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram98_right

def box27686_16_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram98_right 0 0 1 7 (-160753824860105) false).map Grid.toRows)
def box27686_16_gram122_left : Option (Grid 12) := box27686_16_gram122_leftRows.map Grid.ofRows
theorem box27686_16_gram122_left_eq : splitChild? row27686Orientation.signs box27686_16_gram98_right 0 0 1 7 (-160753824860105) false = box27686_16_gram122_left := by decide +kernel

def box27686_16_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram98_right 0 0 1 7 (-160753824860105) true).map Grid.toRows)
def box27686_16_gram122_right : Option (Grid 12) := box27686_16_gram122_rightRows.map Grid.ofRows
theorem box27686_16_gram122_right_eq : splitChild? row27686Orientation.signs box27686_16_gram98_right 0 0 1 7 (-160753824860105) true = box27686_16_gram122_right := by decide +kernel

theorem box27686_16_gram136_run : box27686_16_gram122_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram122_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram122_right

def box27686_16_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram122_right 0 0 1 10 (160753824860104) false).map Grid.toRows)
def box27686_16_gram136_left : Option (Grid 12) := box27686_16_gram136_leftRows.map Grid.ofRows
theorem box27686_16_gram136_left_eq : splitChild? row27686Orientation.signs box27686_16_gram122_right 0 0 1 10 (160753824860104) false = box27686_16_gram136_left := by decide +kernel

def box27686_16_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram122_right 0 0 1 10 (160753824860104) true).map Grid.toRows)
def box27686_16_gram136_right : Option (Grid 12) := box27686_16_gram136_rightRows.map Grid.ofRows
theorem box27686_16_gram136_right_eq : splitChild? row27686Orientation.signs box27686_16_gram122_right 0 0 1 10 (160753824860104) true = box27686_16_gram136_right := by decide +kernel

def box27686_16_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_16_gram137_run0 : Option (Grid 12) := box27686_16_gram137_run0Rows.map Grid.ofRows
theorem box27686_16_gram137_run0_eq : (box27686_16_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_16_gram137_run0 := by decide +kernel

theorem box27686_16_gram137_run : box27686_16_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_16_gram137_run0 :=
  box27686_16_gram137_run0_eq

def box27686_16_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram137_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
def box27686_16_gram137_left : Option (Grid 12) := box27686_16_gram137_leftRows.map Grid.ofRows
theorem box27686_16_gram137_left_eq : splitChild? row27686Orientation.signs box27686_16_gram137_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram137_left := by decide +kernel

def box27686_16_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram137_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
def box27686_16_gram137_right : Option (Grid 12) := box27686_16_gram137_rightRows.map Grid.ofRows
theorem box27686_16_gram137_right_eq : splitChild? row27686Orientation.signs box27686_16_gram137_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram137_right := by decide +kernel

theorem box27686_16_gram221_run : box27686_16_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram21_right

def box27686_16_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram21_right 0 0 1 10 (114579561372767) false).map Grid.toRows)
def box27686_16_gram221_left : Option (Grid 12) := box27686_16_gram221_leftRows.map Grid.ofRows
theorem box27686_16_gram221_left_eq : splitChild? row27686Orientation.signs box27686_16_gram21_right 0 0 1 10 (114579561372767) false = box27686_16_gram221_left := by decide +kernel

def box27686_16_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram21_right 0 0 1 10 (114579561372767) true).map Grid.toRows)
def box27686_16_gram221_right : Option (Grid 12) := box27686_16_gram221_rightRows.map Grid.ofRows
theorem box27686_16_gram221_right_eq : splitChild? row27686Orientation.signs box27686_16_gram21_right 0 0 1 10 (114579561372767) true = box27686_16_gram221_right := by decide +kernel

theorem box27686_16_gram222_run : box27686_16_gram221_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram221_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram221_left

def box27686_16_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram221_left 0 0 3 7 (-31821174685492) false).map Grid.toRows)
def box27686_16_gram222_left : Option (Grid 12) := box27686_16_gram222_leftRows.map Grid.ofRows
theorem box27686_16_gram222_left_eq : splitChild? row27686Orientation.signs box27686_16_gram221_left 0 0 3 7 (-31821174685492) false = box27686_16_gram222_left := by decide +kernel

def box27686_16_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram221_left 0 0 3 7 (-31821174685492) true).map Grid.toRows)
def box27686_16_gram222_right : Option (Grid 12) := box27686_16_gram222_rightRows.map Grid.ofRows
theorem box27686_16_gram222_right_eq : splitChild? row27686Orientation.signs box27686_16_gram221_left 0 0 3 7 (-31821174685492) true = box27686_16_gram222_right := by decide +kernel

def box27686_16_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram222_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_16_gram246_run0 : Option (Grid 12) := box27686_16_gram246_run0Rows.map Grid.ofRows
theorem box27686_16_gram246_run0_eq : (box27686_16_gram222_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_16_gram246_run0 := by decide +kernel

theorem box27686_16_gram246_run : box27686_16_gram222_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_16_gram246_run0 :=
  box27686_16_gram246_run0_eq

def box27686_16_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram246_run0 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram246_left : Option (Grid 12) := box27686_16_gram246_leftRows.map Grid.ofRows
theorem box27686_16_gram246_left_eq : splitChild? row27686Orientation.signs box27686_16_gram246_run0 0 0 1 7 (-68405297885430) false = box27686_16_gram246_left := by decide +kernel

def box27686_16_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram246_run0 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram246_right : Option (Grid 12) := box27686_16_gram246_rightRows.map Grid.ofRows
theorem box27686_16_gram246_right_eq : splitChild? row27686Orientation.signs box27686_16_gram246_run0 0 0 1 7 (-68405297885430) true = box27686_16_gram246_right := by decide +kernel

def box27686_16_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram246_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_16_gram286_run0 : Option (Grid 12) := box27686_16_gram286_run0Rows.map Grid.ofRows
theorem box27686_16_gram286_run0_eq : (box27686_16_gram246_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram286_run0 := by decide +kernel

theorem box27686_16_gram286_run : box27686_16_gram246_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram286_run0 :=
  box27686_16_gram286_run0_eq

def box27686_16_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram286_run0 0 0 1 10 (68405297885429) false).map Grid.toRows)
def box27686_16_gram286_left : Option (Grid 12) := box27686_16_gram286_leftRows.map Grid.ofRows
theorem box27686_16_gram286_left_eq : splitChild? row27686Orientation.signs box27686_16_gram286_run0 0 0 1 10 (68405297885429) false = box27686_16_gram286_left := by decide +kernel

def box27686_16_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram286_run0 0 0 1 10 (68405297885429) true).map Grid.toRows)
def box27686_16_gram286_right : Option (Grid 12) := box27686_16_gram286_rightRows.map Grid.ofRows
theorem box27686_16_gram286_right_eq : splitChild? row27686Orientation.signs box27686_16_gram286_run0 0 0 1 10 (68405297885429) true = box27686_16_gram286_right := by decide +kernel

theorem box27686_16_gram307_run : box27686_16_gram221_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram221_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram221_right

def box27686_16_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram221_right 0 0 3 7 (-31821174685492) false).map Grid.toRows)
def box27686_16_gram307_left : Option (Grid 12) := box27686_16_gram307_leftRows.map Grid.ofRows
theorem box27686_16_gram307_left_eq : splitChild? row27686Orientation.signs box27686_16_gram221_right 0 0 3 7 (-31821174685492) false = box27686_16_gram307_left := by decide +kernel

def box27686_16_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram221_right 0 0 3 7 (-31821174685492) true).map Grid.toRows)
def box27686_16_gram307_right : Option (Grid 12) := box27686_16_gram307_rightRows.map Grid.ofRows
theorem box27686_16_gram307_right_eq : splitChild? row27686Orientation.signs box27686_16_gram221_right 0 0 3 7 (-31821174685492) true = box27686_16_gram307_right := by decide +kernel

def box27686_16_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram307_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_16_gram321_run0 : Option (Grid 12) := box27686_16_gram321_run0Rows.map Grid.ofRows
theorem box27686_16_gram321_run0_eq : (box27686_16_gram307_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_16_gram321_run0 := by decide +kernel

theorem box27686_16_gram321_run : box27686_16_gram307_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_16_gram321_run0 :=
  box27686_16_gram321_run0_eq

def box27686_16_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram321_run0 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram321_left : Option (Grid 12) := box27686_16_gram321_leftRows.map Grid.ofRows
theorem box27686_16_gram321_left_eq : splitChild? row27686Orientation.signs box27686_16_gram321_run0 0 0 1 7 (-68405297885430) false = box27686_16_gram321_left := by decide +kernel

def box27686_16_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram321_run0 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram321_right : Option (Grid 12) := box27686_16_gram321_rightRows.map Grid.ofRows
theorem box27686_16_gram321_right_eq : splitChild? row27686Orientation.signs box27686_16_gram321_run0 0 0 1 7 (-68405297885430) true = box27686_16_gram321_right := by decide +kernel

theorem box27686_16_gram322_run : box27686_16_gram321_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram321_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram321_left

def box27686_16_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram321_left 0 0 1 10 (160753824860104) false).map Grid.toRows)
def box27686_16_gram322_left : Option (Grid 12) := box27686_16_gram322_leftRows.map Grid.ofRows
theorem box27686_16_gram322_left_eq : splitChild? row27686Orientation.signs box27686_16_gram321_left 0 0 1 10 (160753824860104) false = box27686_16_gram322_left := by decide +kernel

def box27686_16_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram321_left 0 0 1 10 (160753824860104) true).map Grid.toRows)
def box27686_16_gram322_right : Option (Grid 12) := box27686_16_gram322_rightRows.map Grid.ofRows
theorem box27686_16_gram322_right_eq : splitChild? row27686Orientation.signs box27686_16_gram321_left 0 0 1 10 (160753824860104) true = box27686_16_gram322_right := by decide +kernel

def box27686_16_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram322_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_16_gram323_run0 : Option (Grid 12) := box27686_16_gram323_run0Rows.map Grid.ofRows
theorem box27686_16_gram323_run0_eq : (box27686_16_gram322_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_16_gram323_run0 := by decide +kernel

theorem box27686_16_gram323_run : box27686_16_gram322_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_16_gram323_run0 :=
  box27686_16_gram323_run0_eq

def box27686_16_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram323_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
def box27686_16_gram323_left : Option (Grid 12) := box27686_16_gram323_leftRows.map Grid.ofRows
theorem box27686_16_gram323_left_eq : splitChild? row27686Orientation.signs box27686_16_gram323_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram323_left := by decide +kernel

def box27686_16_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram323_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
def box27686_16_gram323_right : Option (Grid 12) := box27686_16_gram323_rightRows.map Grid.ofRows
theorem box27686_16_gram323_right_eq : splitChild? row27686Orientation.signs box27686_16_gram323_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram323_right := by decide +kernel

def box27686_16_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram323_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_16_gram324_run0 : Option (Grid 12) := box27686_16_gram324_run0Rows.map Grid.ofRows
theorem box27686_16_gram324_run0_eq : (box27686_16_gram323_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_16_gram324_run0 := by decide +kernel

theorem box27686_16_gram324_run : box27686_16_gram323_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_16_gram324_run0 :=
  box27686_16_gram324_run0_eq

def box27686_16_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram324_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram324_left : Option (Grid 12) := box27686_16_gram324_leftRows.map Grid.ofRows
theorem box27686_16_gram324_left_eq : splitChild? row27686Orientation.signs box27686_16_gram324_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram324_left := by decide +kernel

def box27686_16_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram324_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram324_right : Option (Grid 12) := box27686_16_gram324_rightRows.map Grid.ofRows
theorem box27686_16_gram324_right_eq : splitChild? row27686Orientation.signs box27686_16_gram324_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram324_right := by decide +kernel

def box27686_16_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram324_left.bind (run row27686Orientation.signs 11 0x9741983191409230953140313270a9749143a4714371))).map Grid.toRows)
def box27686_16_gram325_run0 : Option (Grid 12) := box27686_16_gram325_run0Rows.map Grid.ofRows
theorem box27686_16_gram325_run0_eq : (box27686_16_gram324_left.bind (run row27686Orientation.signs 11 0x9741983191409230953140313270a9749143a4714371)) = box27686_16_gram325_run0 := by decide +kernel

theorem box27686_16_gram325_run : box27686_16_gram324_left.bind (run row27686Orientation.signs 11 0x9741983191409230953140313270a9749143a4714371) = box27686_16_gram325_run0 :=
  box27686_16_gram325_run0_eq

def box27686_16_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram325_left : Option (Grid 12) := box27686_16_gram325_leftRows.map Grid.ofRows
theorem box27686_16_gram325_left_eq : splitChild? row27686Orientation.signs box27686_16_gram325_run0 0 0 1 10 (137666693116435) false = box27686_16_gram325_left := by decide +kernel

def box27686_16_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram325_right : Option (Grid 12) := box27686_16_gram325_rightRows.map Grid.ofRows
theorem box27686_16_gram325_right_eq : splitChild? row27686Orientation.signs box27686_16_gram325_run0 0 0 1 10 (137666693116435) true = box27686_16_gram325_right := by decide +kernel

def box27686_16_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram324_right.bind (run row27686Orientation.signs 11 0x40319230437132704375a974957475a1a47197317031))).map Grid.toRows)
def box27686_16_gram356_run0 : Option (Grid 12) := box27686_16_gram356_run0Rows.map Grid.ofRows
theorem box27686_16_gram356_run0_eq : (box27686_16_gram324_right.bind (run row27686Orientation.signs 11 0x40319230437132704375a974957475a1a47197317031)) = box27686_16_gram356_run0 := by decide +kernel

theorem box27686_16_gram356_run : box27686_16_gram324_right.bind (run row27686Orientation.signs 11 0x40319230437132704375a974957475a1a47197317031) = box27686_16_gram356_run0 :=
  box27686_16_gram356_run0_eq

def box27686_16_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram356_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram356_left : Option (Grid 12) := box27686_16_gram356_leftRows.map Grid.ofRows
theorem box27686_16_gram356_left_eq : splitChild? row27686Orientation.signs box27686_16_gram356_run0 0 0 1 10 (137666693116435) false = box27686_16_gram356_left := by decide +kernel

def box27686_16_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram356_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram356_right : Option (Grid 12) := box27686_16_gram356_rightRows.map Grid.ofRows
theorem box27686_16_gram356_right_eq : splitChild? row27686Orientation.signs box27686_16_gram356_run0 0 0 1 10 (137666693116435) true = box27686_16_gram356_right := by decide +kernel

theorem box27686_16_gram383_run : box27686_16_gram323_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram323_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram323_right

def box27686_16_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram323_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram383_left : Option (Grid 12) := box27686_16_gram383_leftRows.map Grid.ofRows
theorem box27686_16_gram383_left_eq : splitChild? row27686Orientation.signs box27686_16_gram323_right 0 0 1 7 (-91492429629099) false = box27686_16_gram383_left := by decide +kernel

def box27686_16_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram323_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram383_right : Option (Grid 12) := box27686_16_gram383_rightRows.map Grid.ofRows
theorem box27686_16_gram383_right_eq : splitChild? row27686Orientation.signs box27686_16_gram323_right 0 0 1 7 (-91492429629099) true = box27686_16_gram383_right := by decide +kernel

def box27686_16_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram383_left.bind (run row27686Orientation.signs 8 0x4031923091434371a941437575a1a471))).map Grid.toRows)
def box27686_16_gram384_run0 : Option (Grid 12) := box27686_16_gram384_run0Rows.map Grid.ofRows
theorem box27686_16_gram384_run0_eq : (box27686_16_gram383_left.bind (run row27686Orientation.signs 8 0x4031923091434371a941437575a1a471)) = box27686_16_gram384_run0 := by decide +kernel

theorem box27686_16_gram384_run : box27686_16_gram383_left.bind (run row27686Orientation.signs 8 0x4031923091434371a941437575a1a471) = box27686_16_gram384_run0 :=
  box27686_16_gram384_run0_eq

def box27686_16_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram384_left : Option (Grid 12) := box27686_16_gram384_leftRows.map Grid.ofRows
theorem box27686_16_gram384_left_eq : splitChild? row27686Orientation.signs box27686_16_gram384_run0 0 0 1 10 (137666693116435) false = box27686_16_gram384_left := by decide +kernel

def box27686_16_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram384_right : Option (Grid 12) := box27686_16_gram384_rightRows.map Grid.ofRows
theorem box27686_16_gram384_right_eq : splitChild? row27686Orientation.signs box27686_16_gram384_run0 0 0 1 10 (137666693116435) true = box27686_16_gram384_right := by decide +kernel

theorem box27686_16_gram396_run : box27686_16_gram384_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram384_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram384_right

def box27686_16_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_right 0 0 3 7 (3991214769448) false).map Grid.toRows)
def box27686_16_gram396_left : Option (Grid 12) := box27686_16_gram396_leftRows.map Grid.ofRows
theorem box27686_16_gram396_left_eq : splitChild? row27686Orientation.signs box27686_16_gram384_right 0 0 3 7 (3991214769448) false = box27686_16_gram396_left := by decide +kernel

def box27686_16_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram384_right 0 0 3 7 (3991214769448) true).map Grid.toRows)
def box27686_16_gram396_right : Option (Grid 12) := box27686_16_gram396_rightRows.map Grid.ofRows
theorem box27686_16_gram396_right_eq : splitChild? row27686Orientation.signs box27686_16_gram384_right 0 0 3 7 (3991214769448) true = box27686_16_gram396_right := by decide +kernel

def box27686_16_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram383_right.bind (run row27686Orientation.signs 5 0x954192304375a4715471))).map Grid.toRows)
def box27686_16_gram425_run0 : Option (Grid 12) := box27686_16_gram425_run0Rows.map Grid.ofRows
theorem box27686_16_gram425_run0_eq : (box27686_16_gram383_right.bind (run row27686Orientation.signs 5 0x954192304375a4715471)) = box27686_16_gram425_run0 := by decide +kernel

theorem box27686_16_gram425_run : box27686_16_gram383_right.bind (run row27686Orientation.signs 5 0x954192304375a4715471) = box27686_16_gram425_run0 :=
  box27686_16_gram425_run0_eq

def box27686_16_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram425_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram425_left : Option (Grid 12) := box27686_16_gram425_leftRows.map Grid.ofRows
theorem box27686_16_gram425_left_eq : splitChild? row27686Orientation.signs box27686_16_gram425_run0 0 0 1 10 (137666693116435) false = box27686_16_gram425_left := by decide +kernel

def box27686_16_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram425_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram425_right : Option (Grid 12) := box27686_16_gram425_rightRows.map Grid.ofRows
theorem box27686_16_gram425_right_eq : splitChild? row27686Orientation.signs box27686_16_gram425_run0 0 0 1 10 (137666693116435) true = box27686_16_gram425_right := by decide +kernel

def box27686_16_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram425_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
def box27686_16_gram443_run0 : Option (Grid 12) := box27686_16_gram443_run0Rows.map Grid.ofRows
theorem box27686_16_gram443_run0_eq : (box27686_16_gram425_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_16_gram443_run0 := by decide +kernel

theorem box27686_16_gram443_run : box27686_16_gram425_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_16_gram443_run0 :=
  box27686_16_gram443_run0_eq

def box27686_16_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram443_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
def box27686_16_gram443_left : Option (Grid 12) := box27686_16_gram443_leftRows.map Grid.ofRows
theorem box27686_16_gram443_left_eq : splitChild? row27686Orientation.signs box27686_16_gram443_run0 0 0 3 7 (3991214769448) false = box27686_16_gram443_left := by decide +kernel

def box27686_16_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram443_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
def box27686_16_gram443_right : Option (Grid 12) := box27686_16_gram443_rightRows.map Grid.ofRows
theorem box27686_16_gram443_right_eq : splitChild? row27686Orientation.signs box27686_16_gram443_run0 0 0 3 7 (3991214769448) true = box27686_16_gram443_right := by decide +kernel

def box27686_16_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram322_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_16_gram462_run0 : Option (Grid 12) := box27686_16_gram462_run0Rows.map Grid.ofRows
theorem box27686_16_gram462_run0_eq : (box27686_16_gram322_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_16_gram462_run0 := by decide +kernel

theorem box27686_16_gram462_run : box27686_16_gram322_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_16_gram462_run0 :=
  box27686_16_gram462_run0_eq

def box27686_16_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram462_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
def box27686_16_gram462_left : Option (Grid 12) := box27686_16_gram462_leftRows.map Grid.ofRows
theorem box27686_16_gram462_left_eq : splitChild? row27686Orientation.signs box27686_16_gram462_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram462_left := by decide +kernel

def box27686_16_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram462_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
def box27686_16_gram462_right : Option (Grid 12) := box27686_16_gram462_rightRows.map Grid.ofRows
theorem box27686_16_gram462_right_eq : splitChild? row27686Orientation.signs box27686_16_gram462_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram462_right := by decide +kernel

def box27686_16_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram321_right.bind (run row27686Orientation.signs 8 0x217321303210217321303270a1737031))).map Grid.toRows)
def box27686_16_gram487_run0 : Option (Grid 12) := box27686_16_gram487_run0Rows.map Grid.ofRows
theorem box27686_16_gram487_run0_eq : (box27686_16_gram321_right.bind (run row27686Orientation.signs 8 0x217321303210217321303270a1737031)) = box27686_16_gram487_run0 := by decide +kernel

theorem box27686_16_gram487_run : box27686_16_gram321_right.bind (run row27686Orientation.signs 8 0x217321303210217321303270a1737031) = box27686_16_gram487_run0 :=
  box27686_16_gram487_run0_eq

def box27686_16_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram487_run0 0 0 1 10 (146040464942813) false).map Grid.toRows)
def box27686_16_gram487_left : Option (Grid 12) := box27686_16_gram487_leftRows.map Grid.ofRows
theorem box27686_16_gram487_left_eq : splitChild? row27686Orientation.signs box27686_16_gram487_run0 0 0 1 10 (146040464942813) false = box27686_16_gram487_left := by decide +kernel

def box27686_16_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram487_run0 0 0 1 10 (146040464942813) true).map Grid.toRows)
def box27686_16_gram487_right : Option (Grid 12) := box27686_16_gram487_rightRows.map Grid.ofRows
theorem box27686_16_gram487_right_eq : splitChild? row27686Orientation.signs box27686_16_gram487_run0 0 0 1 10 (146040464942813) true = box27686_16_gram487_right := by decide +kernel

def box27686_16_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram487_left.bind (run row27686Orientation.signs 3 0xa47121303210))).map Grid.toRows)
def box27686_16_gram488_run0 : Option (Grid 12) := box27686_16_gram488_run0Rows.map Grid.ofRows
theorem box27686_16_gram488_run0_eq : (box27686_16_gram487_left.bind (run row27686Orientation.signs 3 0xa47121303210)) = box27686_16_gram488_run0 := by decide +kernel

theorem box27686_16_gram488_run : box27686_16_gram487_left.bind (run row27686Orientation.signs 3 0xa47121303210) = box27686_16_gram488_run0 :=
  box27686_16_gram488_run0_eq

def box27686_16_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram488_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
def box27686_16_gram488_left : Option (Grid 12) := box27686_16_gram488_leftRows.map Grid.ofRows
theorem box27686_16_gram488_left_eq : splitChild? row27686Orientation.signs box27686_16_gram488_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram488_left := by decide +kernel

def box27686_16_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram488_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
def box27686_16_gram488_right : Option (Grid 12) := box27686_16_gram488_rightRows.map Grid.ofRows
theorem box27686_16_gram488_right_eq : splitChild? row27686Orientation.signs box27686_16_gram488_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram488_right := by decide +kernel

theorem box27686_16_gram516_run : box27686_16_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram0_right

def box27686_16_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_right 0 0 3 7 (111428383134268) false).map Grid.toRows)
def box27686_16_gram516_left : Option (Grid 12) := box27686_16_gram516_leftRows.map Grid.ofRows
theorem box27686_16_gram516_left_eq : splitChild? row27686Orientation.signs box27686_16_gram0_right 0 0 3 7 (111428383134268) false = box27686_16_gram516_left := by decide +kernel

def box27686_16_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram0_right 0 0 3 7 (111428383134268) true).map Grid.toRows)
def box27686_16_gram516_right : Option (Grid 12) := box27686_16_gram516_rightRows.map Grid.ofRows
theorem box27686_16_gram516_right_eq : splitChild? row27686Orientation.signs box27686_16_gram0_right 0 0 3 7 (111428383134268) true = box27686_16_gram516_right := by decide +kernel

theorem box27686_16_gram517_run : box27686_16_gram516_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram516_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram516_left

def box27686_16_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram516_left 0 0 1 7 (-114579561372767) false).map Grid.toRows)
def box27686_16_gram517_left : Option (Grid 12) := box27686_16_gram517_leftRows.map Grid.ofRows
theorem box27686_16_gram517_left_eq : splitChild? row27686Orientation.signs box27686_16_gram516_left 0 0 1 7 (-114579561372767) false = box27686_16_gram517_left := by decide +kernel

def box27686_16_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram516_left 0 0 1 7 (-114579561372767) true).map Grid.toRows)
def box27686_16_gram517_right : Option (Grid 12) := box27686_16_gram517_rightRows.map Grid.ofRows
theorem box27686_16_gram517_right_eq : splitChild? row27686Orientation.signs box27686_16_gram516_left 0 0 1 7 (-114579561372767) true = box27686_16_gram517_right := by decide +kernel

def box27686_16_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram517_left.bind (run row27686Orientation.signs 7 0x3210213032109174217332717531))).map Grid.toRows)
def box27686_16_gram518_run0 : Option (Grid 12) := box27686_16_gram518_run0Rows.map Grid.ofRows
theorem box27686_16_gram518_run0_eq : (box27686_16_gram517_left.bind (run row27686Orientation.signs 7 0x3210213032109174217332717531)) = box27686_16_gram518_run0 := by decide +kernel

theorem box27686_16_gram518_run : box27686_16_gram517_left.bind (run row27686Orientation.signs 7 0x3210213032109174217332717531) = box27686_16_gram518_run0 :=
  box27686_16_gram518_run0_eq

def box27686_16_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_run0 0 0 1 10 (114579561372767) false).map Grid.toRows)
def box27686_16_gram518_left : Option (Grid 12) := box27686_16_gram518_leftRows.map Grid.ofRows
theorem box27686_16_gram518_left_eq : splitChild? row27686Orientation.signs box27686_16_gram518_run0 0 0 1 10 (114579561372767) false = box27686_16_gram518_left := by decide +kernel

def box27686_16_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_run0 0 0 1 10 (114579561372767) true).map Grid.toRows)
def box27686_16_gram518_right : Option (Grid 12) := box27686_16_gram518_rightRows.map Grid.ofRows
theorem box27686_16_gram518_right_eq : splitChild? row27686Orientation.signs box27686_16_gram518_run0 0 0 1 10 (114579561372767) true = box27686_16_gram518_right := by decide +kernel

theorem box27686_16_gram595_run : box27686_16_gram517_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram517_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram517_right

def box27686_16_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram517_right 0 0 1 10 (114579561372767) false).map Grid.toRows)
def box27686_16_gram595_left : Option (Grid 12) := box27686_16_gram595_leftRows.map Grid.ofRows
theorem box27686_16_gram595_left_eq : splitChild? row27686Orientation.signs box27686_16_gram517_right 0 0 1 10 (114579561372767) false = box27686_16_gram595_left := by decide +kernel

def box27686_16_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram517_right 0 0 1 10 (114579561372767) true).map Grid.toRows)
def box27686_16_gram595_right : Option (Grid 12) := box27686_16_gram595_rightRows.map Grid.ofRows
theorem box27686_16_gram595_right_eq : splitChild? row27686Orientation.signs box27686_16_gram517_right 0 0 1 10 (114579561372767) true = box27686_16_gram595_right := by decide +kernel

theorem box27686_16_gram596_run : box27686_16_gram595_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram595_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram595_left

def box27686_16_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram595_left 0 0 3 7 (63678530527681) false).map Grid.toRows)
def box27686_16_gram596_left : Option (Grid 12) := box27686_16_gram596_leftRows.map Grid.ofRows
theorem box27686_16_gram596_left_eq : splitChild? row27686Orientation.signs box27686_16_gram595_left 0 0 3 7 (63678530527681) false = box27686_16_gram596_left := by decide +kernel

def box27686_16_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram595_left 0 0 3 7 (63678530527681) true).map Grid.toRows)
def box27686_16_gram596_right : Option (Grid 12) := box27686_16_gram596_rightRows.map Grid.ofRows
theorem box27686_16_gram596_right_eq : splitChild? row27686Orientation.signs box27686_16_gram595_left 0 0 3 7 (63678530527681) true = box27686_16_gram596_right := by decide +kernel

theorem box27686_16_gram597_run : box27686_16_gram596_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram596_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram596_left

def box27686_16_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram596_left 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram597_left : Option (Grid 12) := box27686_16_gram597_leftRows.map Grid.ofRows
theorem box27686_16_gram597_left_eq : splitChild? row27686Orientation.signs box27686_16_gram596_left 0 0 1 7 (-68405297885430) false = box27686_16_gram597_left := by decide +kernel

def box27686_16_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram596_left 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram597_right : Option (Grid 12) := box27686_16_gram597_rightRows.map Grid.ofRows
theorem box27686_16_gram597_right_eq : splitChild? row27686Orientation.signs box27686_16_gram596_left 0 0 1 7 (-68405297885430) true = box27686_16_gram597_right := by decide +kernel

theorem box27686_16_gram645_run : box27686_16_gram597_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram597_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram597_right

def box27686_16_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram597_right 0 0 1 10 (68405297885429) false).map Grid.toRows)
def box27686_16_gram645_left : Option (Grid 12) := box27686_16_gram645_leftRows.map Grid.ofRows
theorem box27686_16_gram645_left_eq : splitChild? row27686Orientation.signs box27686_16_gram597_right 0 0 1 10 (68405297885429) false = box27686_16_gram645_left := by decide +kernel

def box27686_16_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram597_right 0 0 1 10 (68405297885429) true).map Grid.toRows)
def box27686_16_gram645_right : Option (Grid 12) := box27686_16_gram645_rightRows.map Grid.ofRows
theorem box27686_16_gram645_right_eq : splitChild? row27686Orientation.signs box27686_16_gram597_right 0 0 1 10 (68405297885429) true = box27686_16_gram645_right := by decide +kernel

theorem box27686_16_gram667_run : box27686_16_gram645_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram645_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram645_right

def box27686_16_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram645_right 0 0 3 7 (39803604224388) false).map Grid.toRows)
def box27686_16_gram667_left : Option (Grid 12) := box27686_16_gram667_leftRows.map Grid.ofRows
theorem box27686_16_gram667_left_eq : splitChild? row27686Orientation.signs box27686_16_gram645_right 0 0 3 7 (39803604224388) false = box27686_16_gram667_left := by decide +kernel

def box27686_16_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram645_right 0 0 3 7 (39803604224388) true).map Grid.toRows)
def box27686_16_gram667_right : Option (Grid 12) := box27686_16_gram667_rightRows.map Grid.ofRows
theorem box27686_16_gram667_right_eq : splitChild? row27686Orientation.signs box27686_16_gram645_right 0 0 3 7 (39803604224388) true = box27686_16_gram667_right := by decide +kernel

theorem box27686_16_gram685_run : box27686_16_gram667_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram667_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram667_right

def box27686_16_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram667_right 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram685_left : Option (Grid 12) := box27686_16_gram685_leftRows.map Grid.ofRows
theorem box27686_16_gram685_left_eq : splitChild? row27686Orientation.signs box27686_16_gram667_right 0 0 1 7 (-45318166141761) false = box27686_16_gram685_left := by decide +kernel

def box27686_16_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram667_right 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram685_right : Option (Grid 12) := box27686_16_gram685_rightRows.map Grid.ofRows
theorem box27686_16_gram685_right_eq : splitChild? row27686Orientation.signs box27686_16_gram667_right 0 0 1 7 (-45318166141761) true = box27686_16_gram685_right := by decide +kernel

theorem box27686_16_gram714_run : box27686_16_gram596_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram596_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram596_right

def box27686_16_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram596_right 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram714_left : Option (Grid 12) := box27686_16_gram714_leftRows.map Grid.ofRows
theorem box27686_16_gram714_left_eq : splitChild? row27686Orientation.signs box27686_16_gram596_right 0 0 1 7 (-68405297885430) false = box27686_16_gram714_left := by decide +kernel

def box27686_16_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram596_right 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram714_right : Option (Grid 12) := box27686_16_gram714_rightRows.map Grid.ofRows
theorem box27686_16_gram714_right_eq : splitChild? row27686Orientation.signs box27686_16_gram596_right 0 0 1 7 (-68405297885430) true = box27686_16_gram714_right := by decide +kernel

theorem box27686_16_gram766_run : box27686_16_gram714_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram714_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram714_right

def box27686_16_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram714_right 0 0 1 10 (68405297885429) false).map Grid.toRows)
def box27686_16_gram766_left : Option (Grid 12) := box27686_16_gram766_leftRows.map Grid.ofRows
theorem box27686_16_gram766_left_eq : splitChild? row27686Orientation.signs box27686_16_gram714_right 0 0 1 10 (68405297885429) false = box27686_16_gram766_left := by decide +kernel

def box27686_16_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram714_right 0 0 1 10 (68405297885429) true).map Grid.toRows)
def box27686_16_gram766_right : Option (Grid 12) := box27686_16_gram766_rightRows.map Grid.ofRows
theorem box27686_16_gram766_right_eq : splitChild? row27686Orientation.signs box27686_16_gram714_right 0 0 1 10 (68405297885429) true = box27686_16_gram766_right := by decide +kernel

theorem box27686_16_gram767_run : box27686_16_gram766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram766_left

def box27686_16_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram766_left 0 0 3 7 (87553456830974) false).map Grid.toRows)
def box27686_16_gram767_left : Option (Grid 12) := box27686_16_gram767_leftRows.map Grid.ofRows
theorem box27686_16_gram767_left_eq : splitChild? row27686Orientation.signs box27686_16_gram766_left 0 0 3 7 (87553456830974) false = box27686_16_gram767_left := by decide +kernel

def box27686_16_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram766_left 0 0 3 7 (87553456830974) true).map Grid.toRows)
def box27686_16_gram767_right : Option (Grid 12) := box27686_16_gram767_rightRows.map Grid.ofRows
theorem box27686_16_gram767_right_eq : splitChild? row27686Orientation.signs box27686_16_gram766_left 0 0 3 7 (87553456830974) true = box27686_16_gram767_right := by decide +kernel

def box27686_16_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram767_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
def box27686_16_gram793_run0 : Option (Grid 12) := box27686_16_gram793_run0Rows.map Grid.ofRows
theorem box27686_16_gram793_run0_eq : (box27686_16_gram767_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_16_gram793_run0 := by decide +kernel

theorem box27686_16_gram793_run : box27686_16_gram767_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_16_gram793_run0 :=
  box27686_16_gram793_run0_eq

def box27686_16_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram793_run0 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram793_left : Option (Grid 12) := box27686_16_gram793_leftRows.map Grid.ofRows
theorem box27686_16_gram793_left_eq : splitChild? row27686Orientation.signs box27686_16_gram793_run0 0 0 1 7 (-45318166141761) false = box27686_16_gram793_left := by decide +kernel

def box27686_16_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram793_run0 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram793_right : Option (Grid 12) := box27686_16_gram793_rightRows.map Grid.ofRows
theorem box27686_16_gram793_right_eq : splitChild? row27686Orientation.signs box27686_16_gram793_run0 0 0 1 7 (-45318166141761) true = box27686_16_gram793_right := by decide +kernel

theorem box27686_16_gram818_run : box27686_16_gram766_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram766_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram766_right

def box27686_16_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram766_right 0 0 3 7 (87553456830974) false).map Grid.toRows)
def box27686_16_gram818_left : Option (Grid 12) := box27686_16_gram818_leftRows.map Grid.ofRows
theorem box27686_16_gram818_left_eq : splitChild? row27686Orientation.signs box27686_16_gram766_right 0 0 3 7 (87553456830974) false = box27686_16_gram818_left := by decide +kernel

def box27686_16_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram766_right 0 0 3 7 (87553456830974) true).map Grid.toRows)
def box27686_16_gram818_right : Option (Grid 12) := box27686_16_gram818_rightRows.map Grid.ofRows
theorem box27686_16_gram818_right_eq : splitChild? row27686Orientation.signs box27686_16_gram766_right 0 0 3 7 (87553456830974) true = box27686_16_gram818_right := by decide +kernel

theorem box27686_16_gram819_run : box27686_16_gram818_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram818_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram818_left

def box27686_16_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram818_left 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram819_left : Option (Grid 12) := box27686_16_gram819_leftRows.map Grid.ofRows
theorem box27686_16_gram819_left_eq : splitChild? row27686Orientation.signs box27686_16_gram818_left 0 0 1 7 (-45318166141761) false = box27686_16_gram819_left := by decide +kernel

def box27686_16_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram818_left 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram819_right : Option (Grid 12) := box27686_16_gram819_rightRows.map Grid.ofRows
theorem box27686_16_gram819_right_eq : splitChild? row27686Orientation.signs box27686_16_gram818_left 0 0 1 7 (-45318166141761) true = box27686_16_gram819_right := by decide +kernel

def box27686_16_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram819_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_16_gram827_run0 : Option (Grid 12) := box27686_16_gram827_run0Rows.map Grid.ofRows
theorem box27686_16_gram827_run0_eq : (box27686_16_gram819_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram827_run0 := by decide +kernel

theorem box27686_16_gram827_run : box27686_16_gram819_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram827_run0 :=
  box27686_16_gram827_run0_eq

def box27686_16_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
def box27686_16_gram827_left : Option (Grid 12) := box27686_16_gram827_leftRows.map Grid.ofRows
theorem box27686_16_gram827_left_eq : splitChild? row27686Orientation.signs box27686_16_gram827_run0 0 0 1 10 (91492429629098) false = box27686_16_gram827_left := by decide +kernel

def box27686_16_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
def box27686_16_gram827_right : Option (Grid 12) := box27686_16_gram827_rightRows.map Grid.ofRows
theorem box27686_16_gram827_right_eq : splitChild? row27686Orientation.signs box27686_16_gram827_run0 0 0 1 10 (91492429629098) true = box27686_16_gram827_right := by decide +kernel

theorem box27686_16_gram864_run : box27686_16_gram818_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram818_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram818_right

def box27686_16_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram818_right 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram864_left : Option (Grid 12) := box27686_16_gram864_leftRows.map Grid.ofRows
theorem box27686_16_gram864_left_eq : splitChild? row27686Orientation.signs box27686_16_gram818_right 0 0 1 7 (-45318166141761) false = box27686_16_gram864_left := by decide +kernel

def box27686_16_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram818_right 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram864_right : Option (Grid 12) := box27686_16_gram864_rightRows.map Grid.ofRows
theorem box27686_16_gram864_right_eq : splitChild? row27686Orientation.signs box27686_16_gram818_right 0 0 1 7 (-45318166141761) true = box27686_16_gram864_right := by decide +kernel

theorem box27686_16_gram874_run : box27686_16_gram864_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram864_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram864_right

def box27686_16_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram864_right 0 0 1 10 (91492429629098) false).map Grid.toRows)
def box27686_16_gram874_left : Option (Grid 12) := box27686_16_gram874_leftRows.map Grid.ofRows
theorem box27686_16_gram874_left_eq : splitChild? row27686Orientation.signs box27686_16_gram864_right 0 0 1 10 (91492429629098) false = box27686_16_gram874_left := by decide +kernel

def box27686_16_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram864_right 0 0 1 10 (91492429629098) true).map Grid.toRows)
def box27686_16_gram874_right : Option (Grid 12) := box27686_16_gram874_rightRows.map Grid.ofRows
theorem box27686_16_gram874_right_eq : splitChild? row27686Orientation.signs box27686_16_gram864_right 0 0 1 10 (91492429629098) true = box27686_16_gram874_right := by decide +kernel

def box27686_16_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram874_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_16_gram875_run0 : Option (Grid 12) := box27686_16_gram875_run0Rows.map Grid.ofRows
theorem box27686_16_gram875_run0_eq : (box27686_16_gram874_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_16_gram875_run0 := by decide +kernel

theorem box27686_16_gram875_run : box27686_16_gram874_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_16_gram875_run0 :=
  box27686_16_gram875_run0_eq

def box27686_16_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram875_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
def box27686_16_gram875_left : Option (Grid 12) := box27686_16_gram875_leftRows.map Grid.ofRows
theorem box27686_16_gram875_left_eq : splitChild? row27686Orientation.signs box27686_16_gram875_run0 0 0 3 7 (99490919982621) false = box27686_16_gram875_left := by decide +kernel

def box27686_16_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram875_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
def box27686_16_gram875_right : Option (Grid 12) := box27686_16_gram875_rightRows.map Grid.ofRows
theorem box27686_16_gram875_right_eq : splitChild? row27686Orientation.signs box27686_16_gram875_run0 0 0 3 7 (99490919982621) true = box27686_16_gram875_right := by decide +kernel

theorem box27686_16_gram902_run : box27686_16_gram874_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram874_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram874_right

def box27686_16_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram874_right 0 0 3 7 (99490919982621) false).map Grid.toRows)
def box27686_16_gram902_left : Option (Grid 12) := box27686_16_gram902_leftRows.map Grid.ofRows
theorem box27686_16_gram902_left_eq : splitChild? row27686Orientation.signs box27686_16_gram874_right 0 0 3 7 (99490919982621) false = box27686_16_gram902_left := by decide +kernel

def box27686_16_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram874_right 0 0 3 7 (99490919982621) true).map Grid.toRows)
def box27686_16_gram902_right : Option (Grid 12) := box27686_16_gram902_rightRows.map Grid.ofRows
theorem box27686_16_gram902_right_eq : splitChild? row27686Orientation.signs box27686_16_gram874_right 0 0 3 7 (99490919982621) true = box27686_16_gram902_right := by decide +kernel

theorem box27686_16_gram939_run : box27686_16_gram595_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram595_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram595_right

def box27686_16_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram595_right 0 0 3 7 (63678530527681) false).map Grid.toRows)
def box27686_16_gram939_left : Option (Grid 12) := box27686_16_gram939_leftRows.map Grid.ofRows
theorem box27686_16_gram939_left_eq : splitChild? row27686Orientation.signs box27686_16_gram595_right 0 0 3 7 (63678530527681) false = box27686_16_gram939_left := by decide +kernel

def box27686_16_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram595_right 0 0 3 7 (63678530527681) true).map Grid.toRows)
def box27686_16_gram939_right : Option (Grid 12) := box27686_16_gram939_rightRows.map Grid.ofRows
theorem box27686_16_gram939_right_eq : splitChild? row27686Orientation.signs box27686_16_gram595_right 0 0 3 7 (63678530527681) true = box27686_16_gram939_right := by decide +kernel

theorem box27686_16_gram940_run : box27686_16_gram939_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram939_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram939_left

def box27686_16_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram939_left 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram940_left : Option (Grid 12) := box27686_16_gram940_leftRows.map Grid.ofRows
theorem box27686_16_gram940_left_eq : splitChild? row27686Orientation.signs box27686_16_gram939_left 0 0 1 7 (-68405297885430) false = box27686_16_gram940_left := by decide +kernel

def box27686_16_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram939_left 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram940_right : Option (Grid 12) := box27686_16_gram940_rightRows.map Grid.ofRows
theorem box27686_16_gram940_right_eq : splitChild? row27686Orientation.signs box27686_16_gram939_left 0 0 1 7 (-68405297885430) true = box27686_16_gram940_right := by decide +kernel

theorem box27686_16_gram941_run : box27686_16_gram940_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram940_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram940_left

def box27686_16_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram940_left 0 0 1 10 (160753824860104) false).map Grid.toRows)
def box27686_16_gram941_left : Option (Grid 12) := box27686_16_gram941_leftRows.map Grid.ofRows
theorem box27686_16_gram941_left_eq : splitChild? row27686Orientation.signs box27686_16_gram940_left 0 0 1 10 (160753824860104) false = box27686_16_gram941_left := by decide +kernel

def box27686_16_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram940_left 0 0 1 10 (160753824860104) true).map Grid.toRows)
def box27686_16_gram941_right : Option (Grid 12) := box27686_16_gram941_rightRows.map Grid.ofRows
theorem box27686_16_gram941_right_eq : splitChild? row27686Orientation.signs box27686_16_gram940_left 0 0 1 10 (160753824860104) true = box27686_16_gram941_right := by decide +kernel

def box27686_16_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram941_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_16_gram942_run0 : Option (Grid 12) := box27686_16_gram942_run0Rows.map Grid.ofRows
theorem box27686_16_gram942_run0_eq : (box27686_16_gram941_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_16_gram942_run0 := by decide +kernel

theorem box27686_16_gram942_run : box27686_16_gram941_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_16_gram942_run0 :=
  box27686_16_gram942_run0_eq

def box27686_16_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
def box27686_16_gram942_left : Option (Grid 12) := box27686_16_gram942_leftRows.map Grid.ofRows
theorem box27686_16_gram942_left_eq : splitChild? row27686Orientation.signs box27686_16_gram942_run0 0 0 3 7 (39803604224388) false = box27686_16_gram942_left := by decide +kernel

def box27686_16_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
def box27686_16_gram942_right : Option (Grid 12) := box27686_16_gram942_rightRows.map Grid.ofRows
theorem box27686_16_gram942_right_eq : splitChild? row27686Orientation.signs box27686_16_gram942_run0 0 0 3 7 (39803604224388) true = box27686_16_gram942_right := by decide +kernel

theorem box27686_16_gram943_run : box27686_16_gram942_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram942_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram942_left

def box27686_16_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram943_left : Option (Grid 12) := box27686_16_gram943_leftRows.map Grid.ofRows
theorem box27686_16_gram943_left_eq : splitChild? row27686Orientation.signs box27686_16_gram942_left 0 0 1 7 (-91492429629099) false = box27686_16_gram943_left := by decide +kernel

def box27686_16_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram943_right : Option (Grid 12) := box27686_16_gram943_rightRows.map Grid.ofRows
theorem box27686_16_gram943_right_eq : splitChild? row27686Orientation.signs box27686_16_gram942_left 0 0 1 7 (-91492429629099) true = box27686_16_gram943_right := by decide +kernel

def box27686_16_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram943_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_16_gram969_run0 : Option (Grid 12) := box27686_16_gram969_run0Rows.map Grid.ofRows
theorem box27686_16_gram969_run0_eq : (box27686_16_gram943_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_16_gram969_run0 := by decide +kernel

theorem box27686_16_gram969_run : box27686_16_gram943_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_16_gram969_run0 :=
  box27686_16_gram969_run0_eq

def box27686_16_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram969_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram969_left : Option (Grid 12) := box27686_16_gram969_leftRows.map Grid.ofRows
theorem box27686_16_gram969_left_eq : splitChild? row27686Orientation.signs box27686_16_gram969_run0 0 0 1 10 (137666693116435) false = box27686_16_gram969_left := by decide +kernel

def box27686_16_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram969_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram969_right : Option (Grid 12) := box27686_16_gram969_rightRows.map Grid.ofRows
theorem box27686_16_gram969_right_eq : splitChild? row27686Orientation.signs box27686_16_gram969_run0 0 0 1 10 (137666693116435) true = box27686_16_gram969_right := by decide +kernel

theorem box27686_16_gram1004_run : box27686_16_gram942_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram942_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram942_right

def box27686_16_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram1004_left : Option (Grid 12) := box27686_16_gram1004_leftRows.map Grid.ofRows
theorem box27686_16_gram1004_left_eq : splitChild? row27686Orientation.signs box27686_16_gram942_right 0 0 1 7 (-91492429629099) false = box27686_16_gram1004_left := by decide +kernel

def box27686_16_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram942_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram1004_right : Option (Grid 12) := box27686_16_gram1004_rightRows.map Grid.ofRows
theorem box27686_16_gram1004_right_eq : splitChild? row27686Orientation.signs box27686_16_gram942_right 0 0 1 7 (-91492429629099) true = box27686_16_gram1004_right := by decide +kernel

def box27686_16_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1004_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_16_gram1020_run0 : Option (Grid 12) := box27686_16_gram1020_run0Rows.map Grid.ofRows
theorem box27686_16_gram1020_run0_eq : (box27686_16_gram1004_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_16_gram1020_run0 := by decide +kernel

theorem box27686_16_gram1020_run : box27686_16_gram1004_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_16_gram1020_run0 :=
  box27686_16_gram1020_run0_eq

def box27686_16_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1020_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram1020_left : Option (Grid 12) := box27686_16_gram1020_leftRows.map Grid.ofRows
theorem box27686_16_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1020_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1020_left := by decide +kernel

def box27686_16_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1020_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram1020_right : Option (Grid 12) := box27686_16_gram1020_rightRows.map Grid.ofRows
theorem box27686_16_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1020_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1020_right := by decide +kernel

def box27686_16_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram941_right.bind (run row27686Orientation.signs 2 0xa471a351))).map Grid.toRows)
def box27686_16_gram1047_run0 : Option (Grid 12) := box27686_16_gram1047_run0Rows.map Grid.ofRows
theorem box27686_16_gram1047_run0_eq : (box27686_16_gram941_right.bind (run row27686Orientation.signs 2 0xa471a351)) = box27686_16_gram1047_run0 := by decide +kernel

theorem box27686_16_gram1047_run : box27686_16_gram941_right.bind (run row27686Orientation.signs 2 0xa471a351) = box27686_16_gram1047_run0 :=
  box27686_16_gram1047_run0_eq

def box27686_16_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1047_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
def box27686_16_gram1047_left : Option (Grid 12) := box27686_16_gram1047_leftRows.map Grid.ofRows
theorem box27686_16_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1047_run0 0 0 3 7 (39803604224388) false = box27686_16_gram1047_left := by decide +kernel

def box27686_16_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1047_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
def box27686_16_gram1047_right : Option (Grid 12) := box27686_16_gram1047_rightRows.map Grid.ofRows
theorem box27686_16_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1047_run0 0 0 3 7 (39803604224388) true = box27686_16_gram1047_right := by decide +kernel

def box27686_16_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1047_left.bind (run row27686Orientation.signs 1 0x43a7))).map Grid.toRows)
def box27686_16_gram1048_run0 : Option (Grid 12) := box27686_16_gram1048_run0Rows.map Grid.ofRows
theorem box27686_16_gram1048_run0_eq : (box27686_16_gram1047_left.bind (run row27686Orientation.signs 1 0x43a7)) = box27686_16_gram1048_run0 := by decide +kernel

theorem box27686_16_gram1048_run : box27686_16_gram1047_left.bind (run row27686Orientation.signs 1 0x43a7) = box27686_16_gram1048_run0 :=
  box27686_16_gram1048_run0_eq

def box27686_16_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1048_run0 0 0 1 10 (183840956603773) false).map Grid.toRows)
def box27686_16_gram1048_left : Option (Grid 12) := box27686_16_gram1048_leftRows.map Grid.ofRows
theorem box27686_16_gram1048_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1048_run0 0 0 1 10 (183840956603773) false = box27686_16_gram1048_left := by decide +kernel

def box27686_16_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1048_run0 0 0 1 10 (183840956603773) true).map Grid.toRows)
def box27686_16_gram1048_right : Option (Grid 12) := box27686_16_gram1048_rightRows.map Grid.ofRows
theorem box27686_16_gram1048_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1048_run0 0 0 1 10 (183840956603773) true = box27686_16_gram1048_right := by decide +kernel

def box27686_16_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1048_left.bind (run row27686Orientation.signs 2 0xa03175a3))).map Grid.toRows)
def box27686_16_gram1049_run0 : Option (Grid 12) := box27686_16_gram1049_run0Rows.map Grid.ofRows
theorem box27686_16_gram1049_run0_eq : (box27686_16_gram1048_left.bind (run row27686Orientation.signs 2 0xa03175a3)) = box27686_16_gram1049_run0 := by decide +kernel

theorem box27686_16_gram1049_run : box27686_16_gram1048_left.bind (run row27686Orientation.signs 2 0xa03175a3) = box27686_16_gram1049_run0 :=
  box27686_16_gram1049_run0_eq

def box27686_16_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1049_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram1049_left : Option (Grid 12) := box27686_16_gram1049_leftRows.map Grid.ofRows
theorem box27686_16_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1049_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram1049_left := by decide +kernel

def box27686_16_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1049_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram1049_right : Option (Grid 12) := box27686_16_gram1049_rightRows.map Grid.ofRows
theorem box27686_16_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1049_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram1049_right := by decide +kernel

theorem box27686_16_gram1086_run : box27686_16_gram940_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram940_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram940_right

def box27686_16_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram940_right 0 0 1 10 (160492422845251) false).map Grid.toRows)
def box27686_16_gram1086_left : Option (Grid 12) := box27686_16_gram1086_leftRows.map Grid.ofRows
theorem box27686_16_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_16_gram940_right 0 0 1 10 (160492422845251) false = box27686_16_gram1086_left := by decide +kernel

def box27686_16_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram940_right 0 0 1 10 (160492422845251) true).map Grid.toRows)
def box27686_16_gram1086_right : Option (Grid 12) := box27686_16_gram1086_rightRows.map Grid.ofRows
theorem box27686_16_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_16_gram940_right 0 0 1 10 (160492422845251) true = box27686_16_gram1086_right := by decide +kernel

def box27686_16_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1086_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_16_gram1087_run0 : Option (Grid 12) := box27686_16_gram1087_run0Rows.map Grid.ofRows
theorem box27686_16_gram1087_run0_eq : (box27686_16_gram1086_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_16_gram1087_run0 := by decide +kernel

theorem box27686_16_gram1087_run : box27686_16_gram1086_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_16_gram1087_run0 :=
  box27686_16_gram1087_run0_eq

def box27686_16_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1087_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
def box27686_16_gram1087_left : Option (Grid 12) := box27686_16_gram1087_leftRows.map Grid.ofRows
theorem box27686_16_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1087_run0 0 0 3 7 (39803604224388) false = box27686_16_gram1087_left := by decide +kernel

def box27686_16_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1087_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
def box27686_16_gram1087_right : Option (Grid 12) := box27686_16_gram1087_rightRows.map Grid.ofRows
theorem box27686_16_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1087_run0 0 0 3 7 (39803604224388) true = box27686_16_gram1087_right := by decide +kernel

def box27686_16_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1087_left.bind (run row27686Orientation.signs 5 0x21732130327070327031))).map Grid.toRows)
def box27686_16_gram1088_run0 : Option (Grid 12) := box27686_16_gram1088_run0Rows.map Grid.ofRows
theorem box27686_16_gram1088_run0_eq : (box27686_16_gram1087_left.bind (run row27686Orientation.signs 5 0x21732130327070327031)) = box27686_16_gram1088_run0 := by decide +kernel

theorem box27686_16_gram1088_run : box27686_16_gram1087_left.bind (run row27686Orientation.signs 5 0x21732130327070327031) = box27686_16_gram1088_run0 :=
  box27686_16_gram1088_run0_eq

def box27686_16_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1088_run0 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram1088_left : Option (Grid 12) := box27686_16_gram1088_leftRows.map Grid.ofRows
theorem box27686_16_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1088_run0 0 0 1 7 (-45318166141761) false = box27686_16_gram1088_left := by decide +kernel

def box27686_16_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1088_run0 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram1088_right : Option (Grid 12) := box27686_16_gram1088_rightRows.map Grid.ofRows
theorem box27686_16_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1088_run0 0 0 1 7 (-45318166141761) true = box27686_16_gram1088_right := by decide +kernel

def box27686_16_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1088_left.bind (run row27686Orientation.signs 9 0x923032102173213032102173321021303210))).map Grid.toRows)
def box27686_16_gram1089_run0 : Option (Grid 12) := box27686_16_gram1089_run0Rows.map Grid.ofRows
theorem box27686_16_gram1089_run0_eq : (box27686_16_gram1088_left.bind (run row27686Orientation.signs 9 0x923032102173213032102173321021303210)) = box27686_16_gram1089_run0 := by decide +kernel

theorem box27686_16_gram1089_run : box27686_16_gram1088_left.bind (run row27686Orientation.signs 9 0x923032102173213032102173321021303210) = box27686_16_gram1089_run0 :=
  box27686_16_gram1089_run0_eq

def box27686_16_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1089_run0 0 0 1 10 (137535992109009) false).map Grid.toRows)
def box27686_16_gram1089_left : Option (Grid 12) := box27686_16_gram1089_leftRows.map Grid.ofRows
theorem box27686_16_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1089_run0 0 0 1 10 (137535992109009) false = box27686_16_gram1089_left := by decide +kernel

def box27686_16_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1089_run0 0 0 1 10 (137535992109009) true).map Grid.toRows)
def box27686_16_gram1089_right : Option (Grid 12) := box27686_16_gram1089_rightRows.map Grid.ofRows
theorem box27686_16_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1089_run0 0 0 1 10 (137535992109009) true = box27686_16_gram1089_right := by decide +kernel

def box27686_16_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1089_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_16_gram1105_run0 : Option (Grid 12) := box27686_16_gram1105_run0Rows.map Grid.ofRows
theorem box27686_16_gram1105_run0_eq : (box27686_16_gram1089_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_16_gram1105_run0 := by decide +kernel

theorem box27686_16_gram1105_run : box27686_16_gram1089_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_16_gram1105_run0 :=
  box27686_16_gram1105_run0_eq

def box27686_16_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1105_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
def box27686_16_gram1105_left : Option (Grid 12) := box27686_16_gram1105_leftRows.map Grid.ofRows
theorem box27686_16_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1105_run0 0 0 3 7 (27866141072741) false = box27686_16_gram1105_left := by decide +kernel

def box27686_16_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1105_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
def box27686_16_gram1105_right : Option (Grid 12) := box27686_16_gram1105_rightRows.map Grid.ofRows
theorem box27686_16_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1105_run0 0 0 3 7 (27866141072741) true = box27686_16_gram1105_right := by decide +kernel

theorem box27686_16_gram1131_run : box27686_16_gram1087_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1087_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1087_right

def box27686_16_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1087_right 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram1131_left : Option (Grid 12) := box27686_16_gram1131_leftRows.map Grid.ofRows
theorem box27686_16_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1087_right 0 0 1 7 (-45318166141761) false = box27686_16_gram1131_left := by decide +kernel

def box27686_16_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1087_right 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram1131_right : Option (Grid 12) := box27686_16_gram1131_rightRows.map Grid.ofRows
theorem box27686_16_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1087_right 0 0 1 7 (-45318166141761) true = box27686_16_gram1131_right := by decide +kernel

def box27686_16_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1131_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_16_gram1132_run0 : Option (Grid 12) := box27686_16_gram1132_run0Rows.map Grid.ofRows
theorem box27686_16_gram1132_run0_eq : (box27686_16_gram1131_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_16_gram1132_run0 := by decide +kernel

theorem box27686_16_gram1132_run : box27686_16_gram1131_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_16_gram1132_run0 :=
  box27686_16_gram1132_run0_eq

def box27686_16_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1132_run0 0 0 1 10 (137535992109009) false).map Grid.toRows)
def box27686_16_gram1132_left : Option (Grid 12) := box27686_16_gram1132_leftRows.map Grid.ofRows
theorem box27686_16_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1132_run0 0 0 1 10 (137535992109009) false = box27686_16_gram1132_left := by decide +kernel

def box27686_16_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1132_run0 0 0 1 10 (137535992109009) true).map Grid.toRows)
def box27686_16_gram1132_right : Option (Grid 12) := box27686_16_gram1132_rightRows.map Grid.ofRows
theorem box27686_16_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1132_run0 0 0 1 10 (137535992109009) true = box27686_16_gram1132_right := by decide +kernel

def box27686_16_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1132_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_16_gram1148_run0 : Option (Grid 12) := box27686_16_gram1148_run0Rows.map Grid.ofRows
theorem box27686_16_gram1148_run0_eq : (box27686_16_gram1132_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_16_gram1148_run0 := by decide +kernel

theorem box27686_16_gram1148_run : box27686_16_gram1132_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_16_gram1148_run0 :=
  box27686_16_gram1148_run0_eq

def box27686_16_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1148_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
def box27686_16_gram1148_left : Option (Grid 12) := box27686_16_gram1148_leftRows.map Grid.ofRows
theorem box27686_16_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1148_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1148_left := by decide +kernel

def box27686_16_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1148_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
def box27686_16_gram1148_right : Option (Grid 12) := box27686_16_gram1148_rightRows.map Grid.ofRows
theorem box27686_16_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1148_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1148_right := by decide +kernel

def box27686_16_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1131_right.bind (run row27686Orientation.signs 11 0x21303210217321303210217392302130321021732130))).map Grid.toRows)
def box27686_16_gram1169_run0 : Option (Grid 12) := box27686_16_gram1169_run0Rows.map Grid.ofRows
theorem box27686_16_gram1169_run0_eq : (box27686_16_gram1131_right.bind (run row27686Orientation.signs 11 0x21303210217321303210217392302130321021732130)) = box27686_16_gram1169_run0 := by decide +kernel

theorem box27686_16_gram1169_run : box27686_16_gram1131_right.bind (run row27686Orientation.signs 11 0x21303210217321303210217392302130321021732130) = box27686_16_gram1169_run0 :=
  box27686_16_gram1169_run0_eq

def box27686_16_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1169_run0 0 0 1 10 (137535992109009) false).map Grid.toRows)
def box27686_16_gram1169_left : Option (Grid 12) := box27686_16_gram1169_leftRows.map Grid.ofRows
theorem box27686_16_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1169_run0 0 0 1 10 (137535992109009) false = box27686_16_gram1169_left := by decide +kernel

def box27686_16_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1169_run0 0 0 1 10 (137535992109009) true).map Grid.toRows)
def box27686_16_gram1169_right : Option (Grid 12) := box27686_16_gram1169_rightRows.map Grid.ofRows
theorem box27686_16_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1169_run0 0 0 1 10 (137535992109009) true = box27686_16_gram1169_right := by decide +kernel

theorem box27686_16_gram1217_run : box27686_16_gram939_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram939_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram939_right

def box27686_16_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram939_right 0 0 1 7 (-68405297885430) false).map Grid.toRows)
def box27686_16_gram1217_left : Option (Grid 12) := box27686_16_gram1217_leftRows.map Grid.ofRows
theorem box27686_16_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_16_gram939_right 0 0 1 7 (-68405297885430) false = box27686_16_gram1217_left := by decide +kernel

def box27686_16_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram939_right 0 0 1 7 (-68405297885430) true).map Grid.toRows)
def box27686_16_gram1217_right : Option (Grid 12) := box27686_16_gram1217_rightRows.map Grid.ofRows
theorem box27686_16_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_16_gram939_right 0 0 1 7 (-68405297885430) true = box27686_16_gram1217_right := by decide +kernel

theorem box27686_16_gram1218_run : box27686_16_gram1217_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1217_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1217_left

def box27686_16_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1217_left 0 0 1 10 (160753824860104) false).map Grid.toRows)
def box27686_16_gram1218_left : Option (Grid 12) := box27686_16_gram1218_leftRows.map Grid.ofRows
theorem box27686_16_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1217_left 0 0 1 10 (160753824860104) false = box27686_16_gram1218_left := by decide +kernel

def box27686_16_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1217_left 0 0 1 10 (160753824860104) true).map Grid.toRows)
def box27686_16_gram1218_right : Option (Grid 12) := box27686_16_gram1218_rightRows.map Grid.ofRows
theorem box27686_16_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1217_left 0 0 1 10 (160753824860104) true = box27686_16_gram1218_right := by decide +kernel

theorem box27686_16_gram1219_run : box27686_16_gram1218_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1218_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1218_left

def box27686_16_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1218_left 0 0 3 7 (87553456830974) false).map Grid.toRows)
def box27686_16_gram1219_left : Option (Grid 12) := box27686_16_gram1219_leftRows.map Grid.ofRows
theorem box27686_16_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1218_left 0 0 3 7 (87553456830974) false = box27686_16_gram1219_left := by decide +kernel

def box27686_16_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1218_left 0 0 3 7 (87553456830974) true).map Grid.toRows)
def box27686_16_gram1219_right : Option (Grid 12) := box27686_16_gram1219_rightRows.map Grid.ofRows
theorem box27686_16_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1218_left 0 0 3 7 (87553456830974) true = box27686_16_gram1219_right := by decide +kernel

theorem box27686_16_gram1220_run : box27686_16_gram1219_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1219_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1219_left

def box27686_16_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1219_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
def box27686_16_gram1220_left : Option (Grid 12) := box27686_16_gram1220_leftRows.map Grid.ofRows
theorem box27686_16_gram1220_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1219_left 0 0 1 7 (-91492429629099) false = box27686_16_gram1220_left := by decide +kernel

def box27686_16_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1219_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
def box27686_16_gram1220_right : Option (Grid 12) := box27686_16_gram1220_rightRows.map Grid.ofRows
theorem box27686_16_gram1220_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1219_left 0 0 1 7 (-91492429629099) true = box27686_16_gram1220_right := by decide +kernel

def box27686_16_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1220_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031))).map Grid.toRows)
def box27686_16_gram1226_run0 : Option (Grid 12) := box27686_16_gram1226_run0Rows.map Grid.ofRows
theorem box27686_16_gram1226_run0_eq : (box27686_16_gram1220_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031)) = box27686_16_gram1226_run0 := by decide +kernel

theorem box27686_16_gram1226_run : box27686_16_gram1220_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031) = box27686_16_gram1226_run0 :=
  box27686_16_gram1226_run0_eq

def box27686_16_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1226_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram1226_left : Option (Grid 12) := box27686_16_gram1226_leftRows.map Grid.ofRows
theorem box27686_16_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1226_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1226_left := by decide +kernel

def box27686_16_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1226_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram1226_right : Option (Grid 12) := box27686_16_gram1226_rightRows.map Grid.ofRows
theorem box27686_16_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1226_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1226_right := by decide +kernel

theorem box27686_16_gram1281_run : box27686_16_gram1217_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1217_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1217_right

def box27686_16_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1217_right 0 0 1 10 (160753824860104) false).map Grid.toRows)
def box27686_16_gram1281_left : Option (Grid 12) := box27686_16_gram1281_leftRows.map Grid.ofRows
theorem box27686_16_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1217_right 0 0 1 10 (160753824860104) false = box27686_16_gram1281_left := by decide +kernel

def box27686_16_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1217_right 0 0 1 10 (160753824860104) true).map Grid.toRows)
def box27686_16_gram1281_right : Option (Grid 12) := box27686_16_gram1281_rightRows.map Grid.ofRows
theorem box27686_16_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1217_right 0 0 1 10 (160753824860104) true = box27686_16_gram1281_right := by decide +kernel

theorem box27686_16_gram1282_run : box27686_16_gram1281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1281_left

def box27686_16_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1281_left 0 0 3 7 (87553456830974) false).map Grid.toRows)
def box27686_16_gram1282_left : Option (Grid 12) := box27686_16_gram1282_leftRows.map Grid.ofRows
theorem box27686_16_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1281_left 0 0 3 7 (87553456830974) false = box27686_16_gram1282_left := by decide +kernel

def box27686_16_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1281_left 0 0 3 7 (87553456830974) true).map Grid.toRows)
def box27686_16_gram1282_right : Option (Grid 12) := box27686_16_gram1282_rightRows.map Grid.ofRows
theorem box27686_16_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1281_left 0 0 3 7 (87553456830974) true = box27686_16_gram1282_right := by decide +kernel

theorem box27686_16_gram1283_run : box27686_16_gram1282_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1282_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1282_left

def box27686_16_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1282_left 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram1283_left : Option (Grid 12) := box27686_16_gram1283_leftRows.map Grid.ofRows
theorem box27686_16_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1282_left 0 0 1 7 (-45318166141761) false = box27686_16_gram1283_left := by decide +kernel

def box27686_16_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1282_left 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram1283_right : Option (Grid 12) := box27686_16_gram1283_rightRows.map Grid.ofRows
theorem box27686_16_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1282_left 0 0 1 7 (-45318166141761) true = box27686_16_gram1283_right := by decide +kernel

def box27686_16_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1283_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_16_gram1284_run0 : Option (Grid 12) := box27686_16_gram1284_run0Rows.map Grid.ofRows
theorem box27686_16_gram1284_run0_eq : (box27686_16_gram1283_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_16_gram1284_run0 := by decide +kernel

theorem box27686_16_gram1284_run : box27686_16_gram1283_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_16_gram1284_run0 :=
  box27686_16_gram1284_run0_eq

def box27686_16_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1284_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram1284_left : Option (Grid 12) := box27686_16_gram1284_leftRows.map Grid.ofRows
theorem box27686_16_gram1284_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1284_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1284_left := by decide +kernel

def box27686_16_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1284_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram1284_right : Option (Grid 12) := box27686_16_gram1284_rightRows.map Grid.ofRows
theorem box27686_16_gram1284_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1284_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1284_right := by decide +kernel

def box27686_16_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1284_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_16_gram1285_run0 : Option (Grid 12) := box27686_16_gram1285_run0Rows.map Grid.ofRows
theorem box27686_16_gram1285_run0_eq : (box27686_16_gram1284_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_16_gram1285_run0 := by decide +kernel

theorem box27686_16_gram1285_run : box27686_16_gram1284_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_16_gram1285_run0 :=
  box27686_16_gram1285_run0_eq

def box27686_16_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1285_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
def box27686_16_gram1285_left : Option (Grid 12) := box27686_16_gram1285_leftRows.map Grid.ofRows
theorem box27686_16_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1285_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1285_left := by decide +kernel

def box27686_16_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1285_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
def box27686_16_gram1285_right : Option (Grid 12) := box27686_16_gram1285_rightRows.map Grid.ofRows
theorem box27686_16_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1285_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1285_right := by decide +kernel

theorem box27686_16_gram1354_run : box27686_16_gram1282_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1282_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1282_right

def box27686_16_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1282_right 0 0 1 7 (-45318166141761) false).map Grid.toRows)
def box27686_16_gram1354_left : Option (Grid 12) := box27686_16_gram1354_leftRows.map Grid.ofRows
theorem box27686_16_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1282_right 0 0 1 7 (-45318166141761) false = box27686_16_gram1354_left := by decide +kernel

def box27686_16_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1282_right 0 0 1 7 (-45318166141761) true).map Grid.toRows)
def box27686_16_gram1354_right : Option (Grid 12) := box27686_16_gram1354_rightRows.map Grid.ofRows
theorem box27686_16_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1282_right 0 0 1 7 (-45318166141761) true = box27686_16_gram1354_right := by decide +kernel

def box27686_16_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1354_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_16_gram1355_run0 : Option (Grid 12) := box27686_16_gram1355_run0Rows.map Grid.ofRows
theorem box27686_16_gram1355_run0_eq : (box27686_16_gram1354_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram1355_run0 := by decide +kernel

theorem box27686_16_gram1355_run : box27686_16_gram1354_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram1355_run0 :=
  box27686_16_gram1355_run0_eq

def box27686_16_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1355_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
def box27686_16_gram1355_left : Option (Grid 12) := box27686_16_gram1355_leftRows.map Grid.ofRows
theorem box27686_16_gram1355_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1355_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1355_left := by decide +kernel

def box27686_16_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1355_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
def box27686_16_gram1355_right : Option (Grid 12) := box27686_16_gram1355_rightRows.map Grid.ofRows
theorem box27686_16_gram1355_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1355_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1355_right := by decide +kernel

theorem box27686_16_gram1416_run : box27686_16_gram516_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram516_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram516_right

def box27686_16_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram516_right 0 0 1 10 (114579561372767) false).map Grid.toRows)
def box27686_16_gram1416_left : Option (Grid 12) := box27686_16_gram1416_leftRows.map Grid.ofRows
theorem box27686_16_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_16_gram516_right 0 0 1 10 (114579561372767) false = box27686_16_gram1416_left := by decide +kernel

def box27686_16_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram516_right 0 0 1 10 (114579561372767) true).map Grid.toRows)
def box27686_16_gram1416_right : Option (Grid 12) := box27686_16_gram1416_rightRows.map Grid.ofRows
theorem box27686_16_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_16_gram516_right 0 0 1 10 (114579561372767) true = box27686_16_gram1416_right := by decide +kernel

theorem box27686_16_gram1417_run : box27686_16_gram1416_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1416_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1416_left

def box27686_16_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1416_left 0 0 1 7 (-85039339134659) false).map Grid.toRows)
def box27686_16_gram1417_left : Option (Grid 12) := box27686_16_gram1417_leftRows.map Grid.ofRows
theorem box27686_16_gram1417_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1416_left 0 0 1 7 (-85039339134659) false = box27686_16_gram1417_left := by decide +kernel

def box27686_16_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1416_left 0 0 1 7 (-85039339134659) true).map Grid.toRows)
def box27686_16_gram1417_right : Option (Grid 12) := box27686_16_gram1417_rightRows.map Grid.ofRows
theorem box27686_16_gram1417_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1416_left 0 0 1 7 (-85039339134659) true = box27686_16_gram1417_right := by decide +kernel

theorem box27686_16_gram1419_run : box27686_16_gram1417_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1417_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1417_right

def box27686_16_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1417_right 0 0 3 7 (159178235740855) false).map Grid.toRows)
def box27686_16_gram1419_left : Option (Grid 12) := box27686_16_gram1419_leftRows.map Grid.ofRows
theorem box27686_16_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1417_right 0 0 3 7 (159178235740855) false = box27686_16_gram1419_left := by decide +kernel

def box27686_16_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1417_right 0 0 3 7 (159178235740855) true).map Grid.toRows)
def box27686_16_gram1419_right : Option (Grid 12) := box27686_16_gram1419_rightRows.map Grid.ofRows
theorem box27686_16_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1417_right 0 0 3 7 (159178235740855) true = box27686_16_gram1419_right := by decide +kernel

theorem box27686_16_gram1420_run : box27686_16_gram1419_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1419_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1419_left

def box27686_16_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1419_left 0 0 1 10 (68405297885429) false).map Grid.toRows)
def box27686_16_gram1420_left : Option (Grid 12) := box27686_16_gram1420_leftRows.map Grid.ofRows
theorem box27686_16_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1419_left 0 0 1 10 (68405297885429) false = box27686_16_gram1420_left := by decide +kernel

def box27686_16_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1419_left 0 0 1 10 (68405297885429) true).map Grid.toRows)
def box27686_16_gram1420_right : Option (Grid 12) := box27686_16_gram1420_rightRows.map Grid.ofRows
theorem box27686_16_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1419_left 0 0 1 10 (68405297885429) true = box27686_16_gram1420_right := by decide +kernel

def box27686_16_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1420_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_16_gram1432_run0 : Option (Grid 12) := box27686_16_gram1432_run0Rows.map Grid.ofRows
theorem box27686_16_gram1432_run0_eq : (box27686_16_gram1420_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_16_gram1432_run0 := by decide +kernel

theorem box27686_16_gram1432_run : box27686_16_gram1420_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_16_gram1432_run0 :=
  box27686_16_gram1432_run0_eq

def box27686_16_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1432_run0 0 0 1 7 (-53635186766376) false).map Grid.toRows)
def box27686_16_gram1432_left : Option (Grid 12) := box27686_16_gram1432_leftRows.map Grid.ofRows
theorem box27686_16_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1432_run0 0 0 1 7 (-53635186766376) false = box27686_16_gram1432_left := by decide +kernel

def box27686_16_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1432_run0 0 0 1 7 (-53635186766376) true).map Grid.toRows)
def box27686_16_gram1432_right : Option (Grid 12) := box27686_16_gram1432_rightRows.map Grid.ofRows
theorem box27686_16_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1432_run0 0 0 1 7 (-53635186766376) true = box27686_16_gram1432_right := by decide +kernel

theorem box27686_16_gram1440_run : box27686_16_gram1432_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1432_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1432_right

def box27686_16_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1432_right 0 0 3 7 (135303309437561) false).map Grid.toRows)
def box27686_16_gram1440_left : Option (Grid 12) := box27686_16_gram1440_leftRows.map Grid.ofRows
theorem box27686_16_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1432_right 0 0 3 7 (135303309437561) false = box27686_16_gram1440_left := by decide +kernel

def box27686_16_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1432_right 0 0 3 7 (135303309437561) true).map Grid.toRows)
def box27686_16_gram1440_right : Option (Grid 12) := box27686_16_gram1440_rightRows.map Grid.ofRows
theorem box27686_16_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1432_right 0 0 3 7 (135303309437561) true = box27686_16_gram1440_right := by decide +kernel

theorem box27686_16_gram1441_run : box27686_16_gram1440_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1440_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1440_left

def box27686_16_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1440_left 0 0 1 10 (91492429629098) false).map Grid.toRows)
def box27686_16_gram1441_left : Option (Grid 12) := box27686_16_gram1441_leftRows.map Grid.ofRows
theorem box27686_16_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1440_left 0 0 1 10 (91492429629098) false = box27686_16_gram1441_left := by decide +kernel

def box27686_16_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1440_left 0 0 1 10 (91492429629098) true).map Grid.toRows)
def box27686_16_gram1441_right : Option (Grid 12) := box27686_16_gram1441_rightRows.map Grid.ofRows
theorem box27686_16_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1440_left 0 0 1 10 (91492429629098) true = box27686_16_gram1441_right := by decide +kernel

theorem box27686_16_gram1457_run : box27686_16_gram1441_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1441_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1441_right

def box27686_16_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1441_right 0 0 1 7 (-37933110582234) false).map Grid.toRows)
def box27686_16_gram1457_left : Option (Grid 12) := box27686_16_gram1457_leftRows.map Grid.ofRows
theorem box27686_16_gram1457_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1441_right 0 0 1 7 (-37933110582234) false = box27686_16_gram1457_left := by decide +kernel

def box27686_16_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1441_right 0 0 1 7 (-37933110582234) true).map Grid.toRows)
def box27686_16_gram1457_right : Option (Grid 12) := box27686_16_gram1457_rightRows.map Grid.ofRows
theorem box27686_16_gram1457_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1441_right 0 0 1 7 (-37933110582234) true = box27686_16_gram1457_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
