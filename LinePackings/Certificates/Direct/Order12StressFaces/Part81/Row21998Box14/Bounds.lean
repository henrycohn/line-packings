module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21998_14_start : Option (Grid 12) := box21998_14_startRows.map Grid.ofRows
theorem box21998_14_start_eq : (some (angleStart row21998Pattern row21998Cuts (208959985835573, 209329421742506))) = box21998_14_start := by decide +kernel

def box21998_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_start.bind (run row21998Orientation.signs 23 0x2153213032102153213032102153213032102153213032102153213032102153213032102153b093853121303210))).map Grid.toRows)
def box21998_14_gram0_run0 : Option (Grid 12) := box21998_14_gram0_run0Rows.map Grid.ofRows
theorem box21998_14_gram0_run0_eq : (box21998_14_start.bind (run row21998Orientation.signs 23 0x2153213032102153213032102153213032102153213032102153213032102153213032102153b093853121303210)) = box21998_14_gram0_run0 := by decide +kernel

theorem box21998_14_gram0_run : box21998_14_start.bind (run row21998Orientation.signs 23 0x2153213032102153213032102153213032102153213032102153213032102153213032102153b093853121303210) = box21998_14_gram0_run0 :=
  box21998_14_gram0_run0_eq

def box21998_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram0_run0 0 0 0 8 (121023470286590) false).map Grid.toRows)
def box21998_14_gram0_left : Option (Grid 12) := box21998_14_gram0_leftRows.map Grid.ofRows
theorem box21998_14_gram0_left_eq : splitChild? row21998Orientation.signs box21998_14_gram0_run0 0 0 0 8 (121023470286590) false = box21998_14_gram0_left := by decide +kernel

def box21998_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram0_run0 0 0 0 8 (121023470286590) true).map Grid.toRows)
def box21998_14_gram0_right : Option (Grid 12) := box21998_14_gram0_rightRows.map Grid.ofRows
theorem box21998_14_gram0_right_eq : splitChild? row21998Orientation.signs box21998_14_gram0_run0 0 0 0 8 (121023470286590) true = box21998_14_gram0_right := by decide +kernel

def box21998_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram0_right.bind (run row21998Orientation.signs 2 0x50213210))).map Grid.toRows)
def box21998_14_gram2_run0 : Option (Grid 12) := box21998_14_gram2_run0Rows.map Grid.ofRows
theorem box21998_14_gram2_run0_eq : (box21998_14_gram0_right.bind (run row21998Orientation.signs 2 0x50213210)) = box21998_14_gram2_run0 := by decide +kernel

theorem box21998_14_gram2_run : box21998_14_gram0_right.bind (run row21998Orientation.signs 2 0x50213210) = box21998_14_gram2_run0 :=
  box21998_14_gram2_run0_eq

def box21998_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram2_run0 0 0 2 8 (115944007453658) false).map Grid.toRows)
def box21998_14_gram2_left : Option (Grid 12) := box21998_14_gram2_leftRows.map Grid.ofRows
theorem box21998_14_gram2_left_eq : splitChild? row21998Orientation.signs box21998_14_gram2_run0 0 0 2 8 (115944007453658) false = box21998_14_gram2_left := by decide +kernel

def box21998_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram2_run0 0 0 2 8 (115944007453658) true).map Grid.toRows)
def box21998_14_gram2_right : Option (Grid 12) := box21998_14_gram2_rightRows.map Grid.ofRows
theorem box21998_14_gram2_right_eq : splitChild? row21998Orientation.signs box21998_14_gram2_run0 0 0 2 8 (115944007453658) true = box21998_14_gram2_right := by decide +kernel

def box21998_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram2_left.bind (run row21998Orientation.signs 1 0x9283))).map Grid.toRows)
def box21998_14_gram3_run0 : Option (Grid 12) := box21998_14_gram3_run0Rows.map Grid.ofRows
theorem box21998_14_gram3_run0_eq : (box21998_14_gram2_left.bind (run row21998Orientation.signs 1 0x9283)) = box21998_14_gram3_run0 := by decide +kernel

theorem box21998_14_gram3_run : box21998_14_gram2_left.bind (run row21998Orientation.signs 1 0x9283) = box21998_14_gram3_run0 :=
  box21998_14_gram3_run0_eq

def box21998_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram3_run0 0 0 0 8 (165176446014548) false).map Grid.toRows)
def box21998_14_gram3_left : Option (Grid 12) := box21998_14_gram3_leftRows.map Grid.ofRows
theorem box21998_14_gram3_left_eq : splitChild? row21998Orientation.signs box21998_14_gram3_run0 0 0 0 8 (165176446014548) false = box21998_14_gram3_left := by decide +kernel

def box21998_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram3_run0 0 0 0 8 (165176446014548) true).map Grid.toRows)
def box21998_14_gram3_right : Option (Grid 12) := box21998_14_gram3_rightRows.map Grid.ofRows
theorem box21998_14_gram3_right_eq : splitChild? row21998Orientation.signs box21998_14_gram3_run0 0 0 0 8 (165176446014548) true = box21998_14_gram3_right := by decide +kernel

def box21998_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
def box21998_14_gram23_run0 : Option (Grid 12) := box21998_14_gram23_run0Rows.map Grid.ofRows
theorem box21998_14_gram23_run0_eq : (box21998_14_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_14_gram23_run0 := by decide +kernel

theorem box21998_14_gram23_run : box21998_14_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_14_gram23_run0 :=
  box21998_14_gram23_run0_eq

def box21998_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_run0 0 0 2 8 (75551758043328) false).map Grid.toRows)
def box21998_14_gram23_left : Option (Grid 12) := box21998_14_gram23_leftRows.map Grid.ofRows
theorem box21998_14_gram23_left_eq : splitChild? row21998Orientation.signs box21998_14_gram23_run0 0 0 2 8 (75551758043328) false = box21998_14_gram23_left := by decide +kernel

def box21998_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_run0 0 0 2 8 (75551758043328) true).map Grid.toRows)
def box21998_14_gram23_right : Option (Grid 12) := box21998_14_gram23_rightRows.map Grid.ofRows
theorem box21998_14_gram23_right_eq : splitChild? row21998Orientation.signs box21998_14_gram23_run0 0 0 2 8 (75551758043328) true = box21998_14_gram23_right := by decide +kernel

theorem box21998_14_gram24_run : box21998_14_gram23_left.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram23_left :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram23_left

def box21998_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_left 0 0 0 8 (185462503635066) false).map Grid.toRows)
def box21998_14_gram24_left : Option (Grid 12) := box21998_14_gram24_leftRows.map Grid.ofRows
theorem box21998_14_gram24_left_eq : splitChild? row21998Orientation.signs box21998_14_gram23_left 0 0 0 8 (185462503635066) false = box21998_14_gram24_left := by decide +kernel

def box21998_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_left 0 0 0 8 (185462503635066) true).map Grid.toRows)
def box21998_14_gram24_right : Option (Grid 12) := box21998_14_gram24_rightRows.map Grid.ofRows
theorem box21998_14_gram24_right_eq : splitChild? row21998Orientation.signs box21998_14_gram23_left 0 0 0 8 (185462503635066) true = box21998_14_gram24_right := by decide +kernel

theorem box21998_14_gram43_run : box21998_14_gram23_right.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram23_right :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram23_right

def box21998_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_right 0 0 0 8 (187252933878527) false).map Grid.toRows)
def box21998_14_gram43_left : Option (Grid 12) := box21998_14_gram43_leftRows.map Grid.ofRows
theorem box21998_14_gram43_left_eq : splitChild? row21998Orientation.signs box21998_14_gram23_right 0 0 0 8 (187252933878527) false = box21998_14_gram43_left := by decide +kernel

def box21998_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram23_right 0 0 0 8 (187252933878527) true).map Grid.toRows)
def box21998_14_gram43_right : Option (Grid 12) := box21998_14_gram43_rightRows.map Grid.ofRows
theorem box21998_14_gram43_right_eq : splitChild? row21998Orientation.signs box21998_14_gram23_right 0 0 0 8 (187252933878527) true = box21998_14_gram43_right := by decide +kernel

def box21998_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram43_right.bind (run row21998Orientation.signs 1 0x9180))).map Grid.toRows)
def box21998_14_gram59_run0 : Option (Grid 12) := box21998_14_gram59_run0Rows.map Grid.ofRows
theorem box21998_14_gram59_run0_eq : (box21998_14_gram43_right.bind (run row21998Orientation.signs 1 0x9180)) = box21998_14_gram59_run0 := by decide +kernel

theorem box21998_14_gram59_run : box21998_14_gram43_right.bind (run row21998Orientation.signs 1 0x9180) = box21998_14_gram59_run0 :=
  box21998_14_gram59_run0_eq

def box21998_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram59_run0 0 0 2 8 (95747882748493) false).map Grid.toRows)
def box21998_14_gram59_left : Option (Grid 12) := box21998_14_gram59_leftRows.map Grid.ofRows
theorem box21998_14_gram59_left_eq : splitChild? row21998Orientation.signs box21998_14_gram59_run0 0 0 2 8 (95747882748493) false = box21998_14_gram59_left := by decide +kernel

def box21998_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram59_run0 0 0 2 8 (95747882748493) true).map Grid.toRows)
def box21998_14_gram59_right : Option (Grid 12) := box21998_14_gram59_rightRows.map Grid.ofRows
theorem box21998_14_gram59_right_eq : splitChild? row21998Orientation.signs box21998_14_gram59_run0 0 0 2 8 (95747882748493) true = box21998_14_gram59_right := by decide +kernel

def box21998_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram59_left.bind (run row21998Orientation.signs 4 0x7190978373827082))).map Grid.toRows)
def box21998_14_gram60_run0 : Option (Grid 12) := box21998_14_gram60_run0Rows.map Grid.ofRows
theorem box21998_14_gram60_run0_eq : (box21998_14_gram59_left.bind (run row21998Orientation.signs 4 0x7190978373827082)) = box21998_14_gram60_run0 := by decide +kernel

theorem box21998_14_gram60_run : box21998_14_gram59_left.bind (run row21998Orientation.signs 4 0x7190978373827082) = box21998_14_gram60_run0 :=
  box21998_14_gram60_run0_eq

def box21998_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram60_run0 0 0 0 8 (198291177810516) false).map Grid.toRows)
def box21998_14_gram60_left : Option (Grid 12) := box21998_14_gram60_leftRows.map Grid.ofRows
theorem box21998_14_gram60_left_eq : splitChild? row21998Orientation.signs box21998_14_gram60_run0 0 0 0 8 (198291177810516) false = box21998_14_gram60_left := by decide +kernel

def box21998_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram60_run0 0 0 0 8 (198291177810516) true).map Grid.toRows)
def box21998_14_gram60_right : Option (Grid 12) := box21998_14_gram60_rightRows.map Grid.ofRows
theorem box21998_14_gram60_right_eq : splitChild? row21998Orientation.signs box21998_14_gram60_run0 0 0 0 8 (198291177810516) true = box21998_14_gram60_right := by decide +kernel

def box21998_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram59_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
def box21998_14_gram73_run0 : Option (Grid 12) := box21998_14_gram73_run0Rows.map Grid.ofRows
theorem box21998_14_gram73_run0_eq : (box21998_14_gram59_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_14_gram73_run0 := by decide +kernel

theorem box21998_14_gram73_run : box21998_14_gram59_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_14_gram73_run0 :=
  box21998_14_gram73_run0_eq

def box21998_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram73_run0 0 0 0 8 (198291177810516) false).map Grid.toRows)
def box21998_14_gram73_left : Option (Grid 12) := box21998_14_gram73_leftRows.map Grid.ofRows
theorem box21998_14_gram73_left_eq : splitChild? row21998Orientation.signs box21998_14_gram73_run0 0 0 0 8 (198291177810516) false = box21998_14_gram73_left := by decide +kernel

def box21998_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram73_run0 0 0 0 8 (198291177810516) true).map Grid.toRows)
def box21998_14_gram73_right : Option (Grid 12) := box21998_14_gram73_rightRows.map Grid.ofRows
theorem box21998_14_gram73_right_eq : splitChild? row21998Orientation.signs box21998_14_gram73_run0 0 0 0 8 (198291177810516) true = box21998_14_gram73_right := by decide +kernel

def box21998_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram73_right.bind (run row21998Orientation.signs 11 0x76919781719097817190619091309083708281308410))).map Grid.toRows)
def box21998_14_gram81_run0 : Option (Grid 12) := box21998_14_gram81_run0Rows.map Grid.ofRows
theorem box21998_14_gram81_run0_eq : (box21998_14_gram73_right.bind (run row21998Orientation.signs 11 0x76919781719097817190619091309083708281308410)) = box21998_14_gram81_run0 := by decide +kernel

theorem box21998_14_gram81_run : box21998_14_gram73_right.bind (run row21998Orientation.signs 11 0x76919781719097817190619091309083708281308410) = box21998_14_gram81_run0 :=
  box21998_14_gram81_run0_eq

def box21998_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram81_run0 0 0 2 8 (105845945101075) false).map Grid.toRows)
def box21998_14_gram81_left : Option (Grid 12) := box21998_14_gram81_leftRows.map Grid.ofRows
theorem box21998_14_gram81_left_eq : splitChild? row21998Orientation.signs box21998_14_gram81_run0 0 0 2 8 (105845945101075) false = box21998_14_gram81_left := by decide +kernel

def box21998_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram81_run0 0 0 2 8 (105845945101075) true).map Grid.toRows)
def box21998_14_gram81_right : Option (Grid 12) := box21998_14_gram81_rightRows.map Grid.ofRows
theorem box21998_14_gram81_right_eq : splitChild? row21998Orientation.signs box21998_14_gram81_run0 0 0 2 8 (105845945101075) true = box21998_14_gram81_right := by decide +kernel

theorem box21998_14_gram96_run : box21998_14_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram2_right

def box21998_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram2_right 0 0 0 8 (165176446014548) false).map Grid.toRows)
def box21998_14_gram96_left : Option (Grid 12) := box21998_14_gram96_leftRows.map Grid.ofRows
theorem box21998_14_gram96_left_eq : splitChild? row21998Orientation.signs box21998_14_gram2_right 0 0 0 8 (165176446014548) false = box21998_14_gram96_left := by decide +kernel

def box21998_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram2_right 0 0 0 8 (165176446014548) true).map Grid.toRows)
def box21998_14_gram96_right : Option (Grid 12) := box21998_14_gram96_rightRows.map Grid.ofRows
theorem box21998_14_gram96_right_eq : splitChild? row21998Orientation.signs box21998_14_gram2_right 0 0 0 8 (165176446014548) true = box21998_14_gram96_right := by decide +kernel

theorem box21998_14_gram98_run : box21998_14_gram96_right.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram96_right :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram96_right

def box21998_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram96_right 0 0 2 8 (159526830051132) false).map Grid.toRows)
def box21998_14_gram98_left : Option (Grid 12) := box21998_14_gram98_leftRows.map Grid.ofRows
theorem box21998_14_gram98_left_eq : splitChild? row21998Orientation.signs box21998_14_gram96_right 0 0 2 8 (159526830051132) false = box21998_14_gram98_left := by decide +kernel

def box21998_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram96_right 0 0 2 8 (159526830051132) true).map Grid.toRows)
def box21998_14_gram98_right : Option (Grid 12) := box21998_14_gram98_rightRows.map Grid.ofRows
theorem box21998_14_gram98_right_eq : splitChild? row21998Orientation.signs box21998_14_gram96_right 0 0 2 8 (159526830051132) true = box21998_14_gram98_right := by decide +kernel

def box21998_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram98_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_14_gram99_run0 : Option (Grid 12) := box21998_14_gram99_run0Rows.map Grid.ofRows
theorem box21998_14_gram99_run0_eq : (box21998_14_gram98_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_14_gram99_run0 := by decide +kernel

theorem box21998_14_gram99_run : box21998_14_gram98_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_14_gram99_run0 :=
  box21998_14_gram99_run0_eq

def box21998_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram99_run0 0 0 0 8 (187252933878527) false).map Grid.toRows)
def box21998_14_gram99_left : Option (Grid 12) := box21998_14_gram99_leftRows.map Grid.ofRows
theorem box21998_14_gram99_left_eq : splitChild? row21998Orientation.signs box21998_14_gram99_run0 0 0 0 8 (187252933878527) false = box21998_14_gram99_left := by decide +kernel

def box21998_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram99_run0 0 0 0 8 (187252933878527) true).map Grid.toRows)
def box21998_14_gram99_right : Option (Grid 12) := box21998_14_gram99_rightRows.map Grid.ofRows
theorem box21998_14_gram99_right_eq : splitChild? row21998Orientation.signs box21998_14_gram99_run0 0 0 0 8 (187252933878527) true = box21998_14_gram99_right := by decide +kernel

def box21998_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram99_right.bind (run row21998Orientation.signs 5 0x91309083918081308410))).map Grid.toRows)
def box21998_14_gram105_run0 : Option (Grid 12) := box21998_14_gram105_run0Rows.map Grid.ofRows
theorem box21998_14_gram105_run0_eq : (box21998_14_gram99_right.bind (run row21998Orientation.signs 5 0x91309083918081308410)) = box21998_14_gram105_run0 := by decide +kernel

theorem box21998_14_gram105_run : box21998_14_gram99_right.bind (run row21998Orientation.signs 5 0x91309083918081308410) = box21998_14_gram105_run0 :=
  box21998_14_gram105_run0_eq

def box21998_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram105_run0 0 0 2 8 (137735418752395) false).map Grid.toRows)
def box21998_14_gram105_left : Option (Grid 12) := box21998_14_gram105_leftRows.map Grid.ofRows
theorem box21998_14_gram105_left_eq : splitChild? row21998Orientation.signs box21998_14_gram105_run0 0 0 2 8 (137735418752395) false = box21998_14_gram105_left := by decide +kernel

def box21998_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram105_run0 0 0 2 8 (137735418752395) true).map Grid.toRows)
def box21998_14_gram105_right : Option (Grid 12) := box21998_14_gram105_rightRows.map Grid.ofRows
theorem box21998_14_gram105_right_eq : splitChild? row21998Orientation.signs box21998_14_gram105_run0 0 0 2 8 (137735418752395) true = box21998_14_gram105_right := by decide +kernel

theorem box21998_14_gram106_run : box21998_14_gram105_left.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram105_left :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram105_left

def box21998_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram105_left 0 0 0 8 (198291177810516) false).map Grid.toRows)
def box21998_14_gram106_left : Option (Grid 12) := box21998_14_gram106_leftRows.map Grid.ofRows
theorem box21998_14_gram106_left_eq : splitChild? row21998Orientation.signs box21998_14_gram105_left 0 0 0 8 (198291177810516) false = box21998_14_gram106_left := by decide +kernel

def box21998_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram105_left 0 0 0 8 (198291177810516) true).map Grid.toRows)
def box21998_14_gram106_right : Option (Grid 12) := box21998_14_gram106_rightRows.map Grid.ofRows
theorem box21998_14_gram106_right_eq : splitChild? row21998Orientation.signs box21998_14_gram105_left 0 0 0 8 (198291177810516) true = box21998_14_gram106_right := by decide +kernel

def box21998_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram106_right.bind (run row21998Orientation.signs 7 0x4391409161909460913090838130))).map Grid.toRows)
def box21998_14_gram116_run0 : Option (Grid 12) := box21998_14_gram116_run0Rows.map Grid.ofRows
theorem box21998_14_gram116_run0_eq : (box21998_14_gram106_right.bind (run row21998Orientation.signs 7 0x4391409161909460913090838130)) = box21998_14_gram116_run0 := by decide +kernel

theorem box21998_14_gram116_run : box21998_14_gram106_right.bind (run row21998Orientation.signs 7 0x4391409161909460913090838130) = box21998_14_gram116_run0 :=
  box21998_14_gram116_run0_eq

def box21998_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram116_run0 0 0 2 8 (126839713103026) false).map Grid.toRows)
def box21998_14_gram116_left : Option (Grid 12) := box21998_14_gram116_leftRows.map Grid.ofRows
theorem box21998_14_gram116_left_eq : splitChild? row21998Orientation.signs box21998_14_gram116_run0 0 0 2 8 (126839713103026) false = box21998_14_gram116_left := by decide +kernel

def box21998_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram116_run0 0 0 2 8 (126839713103026) true).map Grid.toRows)
def box21998_14_gram116_right : Option (Grid 12) := box21998_14_gram116_rightRows.map Grid.ofRows
theorem box21998_14_gram116_right_eq : splitChild? row21998Orientation.signs box21998_14_gram116_run0 0 0 2 8 (126839713103026) true = box21998_14_gram116_right := by decide +kernel

def box21998_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram116_right.bind (run row21998Orientation.signs 7 0xa941946071852185718285212180))).map Grid.toRows)
def box21998_14_gram124_run0 : Option (Grid 12) := box21998_14_gram124_run0Rows.map Grid.ofRows
theorem box21998_14_gram124_run0_eq : (box21998_14_gram116_right.bind (run row21998Orientation.signs 7 0xa941946071852185718285212180)) = box21998_14_gram124_run0 := by decide +kernel

theorem box21998_14_gram124_run : box21998_14_gram116_right.bind (run row21998Orientation.signs 7 0xa941946071852185718285212180) = box21998_14_gram124_run0 :=
  box21998_14_gram124_run0_eq

def box21998_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram124_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
def box21998_14_gram124_left : Option (Grid 12) := box21998_14_gram124_leftRows.map Grid.ofRows
theorem box21998_14_gram124_left_eq : splitChild? row21998Orientation.signs box21998_14_gram124_run0 0 0 0 8 (203810299776511) false = box21998_14_gram124_left := by decide +kernel

def box21998_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram124_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
def box21998_14_gram124_right : Option (Grid 12) := box21998_14_gram124_rightRows.map Grid.ofRows
theorem box21998_14_gram124_right_eq : splitChild? row21998Orientation.signs box21998_14_gram124_run0 0 0 0 8 (203810299776511) true = box21998_14_gram124_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
