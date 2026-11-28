module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box8141_14_start : Option (Grid 12) := box8141_14_startRows.map Grid.ofRows
theorem box8141_14_start_eq : (some (angleStart row8141Pattern row8141Cuts (208959985835573, 209329421742506))) = box8141_14_start := by decide +kernel

def box8141_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_start.bind (run row8141Orientation.signs 13 0xb39883744021214085ba87b985b9b49872949674a17491429042))).map Grid.toRows)
def box8141_14_gram0_run0 : Option (Grid 12) := box8141_14_gram0_run0Rows.map Grid.ofRows
theorem box8141_14_gram0_run0_eq : (box8141_14_start.bind (run row8141Orientation.signs 13 0xb39883744021214085ba87b985b9b49872949674a17491429042)) = box8141_14_gram0_run0 := by decide +kernel

theorem box8141_14_gram0_run : box8141_14_start.bind (run row8141Orientation.signs 13 0xb39883744021214085ba87b985b9b49872949674a17491429042) = box8141_14_gram0_run0 :=
  box8141_14_gram0_run0_eq

def box8141_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram0_run0 0 0 1 9 (124307118605930) false).map Grid.toRows)
def box8141_14_gram0_left : Option (Grid 12) := box8141_14_gram0_leftRows.map Grid.ofRows
theorem box8141_14_gram0_left_eq : splitChild? row8141Orientation.signs box8141_14_gram0_run0 0 0 1 9 (124307118605930) false = box8141_14_gram0_left := by decide +kernel

def box8141_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram0_run0 0 0 1 9 (124307118605930) true).map Grid.toRows)
def box8141_14_gram0_right : Option (Grid 12) := box8141_14_gram0_rightRows.map Grid.ofRows
theorem box8141_14_gram0_right_eq : splitChild? row8141Orientation.signs box8141_14_gram0_run0 0 0 1 9 (124307118605930) true = box8141_14_gram0_right := by decide +kernel

def box8141_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram0_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b98194))).map Grid.toRows)
def box8141_14_gram1_run0 : Option (Grid 12) := box8141_14_gram1_run0Rows.map Grid.ofRows
theorem box8141_14_gram1_run0_eq : (box8141_14_gram0_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b98194)) = box8141_14_gram1_run0 := by decide +kernel

theorem box8141_14_gram1_run : box8141_14_gram0_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b98194) = box8141_14_gram1_run0 :=
  box8141_14_gram1_run0_eq

def box8141_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram1_run0 0 0 1 7 (82542569906521) false).map Grid.toRows)
def box8141_14_gram1_left : Option (Grid 12) := box8141_14_gram1_leftRows.map Grid.ofRows
theorem box8141_14_gram1_left_eq : splitChild? row8141Orientation.signs box8141_14_gram1_run0 0 0 1 7 (82542569906521) false = box8141_14_gram1_left := by decide +kernel

def box8141_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram1_run0 0 0 1 7 (82542569906521) true).map Grid.toRows)
def box8141_14_gram1_right : Option (Grid 12) := box8141_14_gram1_rightRows.map Grid.ofRows
theorem box8141_14_gram1_right_eq : splitChild? row8141Orientation.signs box8141_14_gram1_run0 0 0 1 7 (82542569906521) true = box8141_14_gram1_right := by decide +kernel

def box8141_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram1_left.bind (run row8141Orientation.signs 4 0x96b776b996b73210))).map Grid.toRows)
def box8141_14_gram2_run0 : Option (Grid 12) := box8141_14_gram2_run0Rows.map Grid.ofRows
theorem box8141_14_gram2_run0_eq : (box8141_14_gram1_left.bind (run row8141Orientation.signs 4 0x96b776b996b73210)) = box8141_14_gram2_run0 := by decide +kernel

theorem box8141_14_gram2_run : box8141_14_gram1_left.bind (run row8141Orientation.signs 4 0x96b776b996b73210) = box8141_14_gram2_run0 :=
  box8141_14_gram2_run0_eq

def box8141_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram2_run0 0 0 1 9 (85569654679453) false).map Grid.toRows)
def box8141_14_gram2_left : Option (Grid 12) := box8141_14_gram2_leftRows.map Grid.ofRows
theorem box8141_14_gram2_left_eq : splitChild? row8141Orientation.signs box8141_14_gram2_run0 0 0 1 9 (85569654679453) false = box8141_14_gram2_left := by decide +kernel

def box8141_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram2_run0 0 0 1 9 (85569654679453) true).map Grid.toRows)
def box8141_14_gram2_right : Option (Grid 12) := box8141_14_gram2_rightRows.map Grid.ofRows
theorem box8141_14_gram2_right_eq : splitChild? row8141Orientation.signs box8141_14_gram2_run0 0 0 1 9 (85569654679453) true = box8141_14_gram2_right := by decide +kernel

def box8141_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
def box8141_14_gram4_run0 : Option (Grid 12) := box8141_14_gram4_run0Rows.map Grid.ofRows
theorem box8141_14_gram4_run0_eq : (box8141_14_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_14_gram4_run0 := by decide +kernel

theorem box8141_14_gram4_run : box8141_14_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_14_gram4_run0 :=
  box8141_14_gram4_run0_eq

def box8141_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram4_run0 0 0 1 7 (55660466082615) false).map Grid.toRows)
def box8141_14_gram4_left : Option (Grid 12) := box8141_14_gram4_leftRows.map Grid.ofRows
theorem box8141_14_gram4_left_eq : splitChild? row8141Orientation.signs box8141_14_gram4_run0 0 0 1 7 (55660466082615) false = box8141_14_gram4_left := by decide +kernel

def box8141_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram4_run0 0 0 1 7 (55660466082615) true).map Grid.toRows)
def box8141_14_gram4_right : Option (Grid 12) := box8141_14_gram4_rightRows.map Grid.ofRows
theorem box8141_14_gram4_right_eq : splitChild? row8141Orientation.signs box8141_14_gram4_run0 0 0 1 7 (55660466082615) true = box8141_14_gram4_right := by decide +kernel

def box8141_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram4_right.bind (run row8141Orientation.signs 5 0x8041b173907340717031))).map Grid.toRows)
def box8141_14_gram6_run0 : Option (Grid 12) := box8141_14_gram6_run0Rows.map Grid.ofRows
theorem box8141_14_gram6_run0_eq : (box8141_14_gram4_right.bind (run row8141Orientation.signs 5 0x8041b173907340717031)) = box8141_14_gram6_run0 := by decide +kernel

theorem box8141_14_gram6_run : box8141_14_gram4_right.bind (run row8141Orientation.signs 5 0x8041b173907340717031) = box8141_14_gram6_run0 :=
  box8141_14_gram6_run0_eq

def box8141_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram6_run0 0 0 1 9 (104938386642691) false).map Grid.toRows)
def box8141_14_gram6_left : Option (Grid 12) := box8141_14_gram6_leftRows.map Grid.ofRows
theorem box8141_14_gram6_left_eq : splitChild? row8141Orientation.signs box8141_14_gram6_run0 0 0 1 9 (104938386642691) false = box8141_14_gram6_left := by decide +kernel

def box8141_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram6_run0 0 0 1 9 (104938386642691) true).map Grid.toRows)
def box8141_14_gram6_right : Option (Grid 12) := box8141_14_gram6_rightRows.map Grid.ofRows
theorem box8141_14_gram6_right_eq : splitChild? row8141Orientation.signs box8141_14_gram6_run0 0 0 1 9 (104938386642691) true = box8141_14_gram6_right := by decide +kernel

theorem box8141_14_gram8_run : box8141_14_gram6_right.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram6_right :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram6_right

def box8141_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram6_right 0 0 1 7 (69101517994568) false).map Grid.toRows)
def box8141_14_gram8_left : Option (Grid 12) := box8141_14_gram8_leftRows.map Grid.ofRows
theorem box8141_14_gram8_left_eq : splitChild? row8141Orientation.signs box8141_14_gram6_right 0 0 1 7 (69101517994568) false = box8141_14_gram8_left := by decide +kernel

def box8141_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram6_right 0 0 1 7 (69101517994568) true).map Grid.toRows)
def box8141_14_gram8_right : Option (Grid 12) := box8141_14_gram8_rightRows.map Grid.ofRows
theorem box8141_14_gram8_right_eq : splitChild? row8141Orientation.signs box8141_14_gram6_right 0 0 1 7 (69101517994568) true = box8141_14_gram8_right := by decide +kernel

def box8141_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram1_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b996b776b996b7))).map Grid.toRows)
def box8141_14_gram41_run0 : Option (Grid 12) := box8141_14_gram41_run0Rows.map Grid.ofRows
theorem box8141_14_gram41_run0_eq : (box8141_14_gram1_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b996b776b996b7)) = box8141_14_gram41_run0 := by decide +kernel

theorem box8141_14_gram41_run : box8141_14_gram1_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b996b776b996b7) = box8141_14_gram41_run0 :=
  box8141_14_gram41_run0_eq

def box8141_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram41_run0 0 0 1 9 (85569654679453) false).map Grid.toRows)
def box8141_14_gram41_left : Option (Grid 12) := box8141_14_gram41_leftRows.map Grid.ofRows
theorem box8141_14_gram41_left_eq : splitChild? row8141Orientation.signs box8141_14_gram41_run0 0 0 1 9 (85569654679453) false = box8141_14_gram41_left := by decide +kernel

def box8141_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram41_run0 0 0 1 9 (85569654679453) true).map Grid.toRows)
def box8141_14_gram41_right : Option (Grid 12) := box8141_14_gram41_rightRows.map Grid.ofRows
theorem box8141_14_gram41_right_eq : splitChild? row8141Orientation.signs box8141_14_gram41_run0 0 0 1 9 (85569654679453) true = box8141_14_gram41_right := by decide +kernel

def box8141_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram41_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
def box8141_14_gram43_run0 : Option (Grid 12) := box8141_14_gram43_run0Rows.map Grid.ofRows
theorem box8141_14_gram43_run0_eq : (box8141_14_gram41_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_14_gram43_run0 := by decide +kernel

theorem box8141_14_gram43_run : box8141_14_gram41_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_14_gram43_run0 :=
  box8141_14_gram43_run0_eq

def box8141_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram43_run0 0 0 1 7 (108155930982222) false).map Grid.toRows)
def box8141_14_gram43_left : Option (Grid 12) := box8141_14_gram43_leftRows.map Grid.ofRows
theorem box8141_14_gram43_left_eq : splitChild? row8141Orientation.signs box8141_14_gram43_run0 0 0 1 7 (108155930982222) false = box8141_14_gram43_left := by decide +kernel

def box8141_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram43_run0 0 0 1 7 (108155930982222) true).map Grid.toRows)
def box8141_14_gram43_right : Option (Grid 12) := box8141_14_gram43_rightRows.map Grid.ofRows
theorem box8141_14_gram43_right_eq : splitChild? row8141Orientation.signs box8141_14_gram43_run0 0 0 1 7 (108155930982222) true = box8141_14_gram43_right := by decide +kernel

def box8141_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram43_left.bind (run row8141Orientation.signs 5 0x90418041437140717031))).map Grid.toRows)
def box8141_14_gram44_run0 : Option (Grid 12) := box8141_14_gram44_run0Rows.map Grid.ofRows
theorem box8141_14_gram44_run0_eq : (box8141_14_gram43_left.bind (run row8141Orientation.signs 5 0x90418041437140717031)) = box8141_14_gram44_run0 := by decide +kernel

theorem box8141_14_gram44_run : box8141_14_gram43_left.bind (run row8141Orientation.signs 5 0x90418041437140717031) = box8141_14_gram44_run0 :=
  box8141_14_gram44_run0_eq

def box8141_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram44_run0 0 0 1 9 (104938386642691) false).map Grid.toRows)
def box8141_14_gram44_left : Option (Grid 12) := box8141_14_gram44_leftRows.map Grid.ofRows
theorem box8141_14_gram44_left_eq : splitChild? row8141Orientation.signs box8141_14_gram44_run0 0 0 1 9 (104938386642691) false = box8141_14_gram44_left := by decide +kernel

def box8141_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram44_run0 0 0 1 9 (104938386642691) true).map Grid.toRows)
def box8141_14_gram44_right : Option (Grid 12) := box8141_14_gram44_rightRows.map Grid.ofRows
theorem box8141_14_gram44_right_eq : splitChild? row8141Orientation.signs box8141_14_gram44_run0 0 0 1 9 (104938386642691) true = box8141_14_gram44_right := by decide +kernel

def box8141_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram44_right.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_14_gram48_run0 : Option (Grid 12) := box8141_14_gram48_run0Rows.map Grid.ofRows
theorem box8141_14_gram48_run0_eq : (box8141_14_gram44_right.bind (run row8141Orientation.signs 1 0x5194)) = box8141_14_gram48_run0 := by decide +kernel

theorem box8141_14_gram48_run : box8141_14_gram44_right.bind (run row8141Orientation.signs 1 0x5194) = box8141_14_gram48_run0 :=
  box8141_14_gram48_run0_eq

def box8141_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram48_run0 0 0 1 7 (95349250444371) false).map Grid.toRows)
def box8141_14_gram48_left : Option (Grid 12) := box8141_14_gram48_leftRows.map Grid.ofRows
theorem box8141_14_gram48_left_eq : splitChild? row8141Orientation.signs box8141_14_gram48_run0 0 0 1 7 (95349250444371) false = box8141_14_gram48_left := by decide +kernel

def box8141_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram48_run0 0 0 1 7 (95349250444371) true).map Grid.toRows)
def box8141_14_gram48_right : Option (Grid 12) := box8141_14_gram48_rightRows.map Grid.ofRows
theorem box8141_14_gram48_right_eq : splitChild? row8141Orientation.signs box8141_14_gram48_run0 0 0 1 7 (95349250444371) true = box8141_14_gram48_right := by decide +kernel

theorem box8141_14_gram70_run : box8141_14_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram0_right

def box8141_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram0_right 0 0 1 7 (75416062200080) false).map Grid.toRows)
def box8141_14_gram70_left : Option (Grid 12) := box8141_14_gram70_leftRows.map Grid.ofRows
theorem box8141_14_gram70_left_eq : splitChild? row8141Orientation.signs box8141_14_gram0_right 0 0 1 7 (75416062200080) false = box8141_14_gram70_left := by decide +kernel

def box8141_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram0_right 0 0 1 7 (75416062200080) true).map Grid.toRows)
def box8141_14_gram70_right : Option (Grid 12) := box8141_14_gram70_rightRows.map Grid.ofRows
theorem box8141_14_gram70_right_eq : splitChild? row8141Orientation.signs box8141_14_gram0_right 0 0 1 7 (75416062200080) true = box8141_14_gram70_right := by decide +kernel

def box8141_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram70_left.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
def box8141_14_gram71_run0 : Option (Grid 12) := box8141_14_gram71_run0Rows.map Grid.ofRows
theorem box8141_14_gram71_run0_eq : (box8141_14_gram70_left.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_14_gram71_run0 := by decide +kernel

theorem box8141_14_gram71_run : box8141_14_gram70_left.bind (run row8141Orientation.signs 1 0x76b9) = box8141_14_gram71_run0 :=
  box8141_14_gram71_run0_eq

def box8141_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram71_run0 0 0 1 9 (163044582532407) false).map Grid.toRows)
def box8141_14_gram71_left : Option (Grid 12) := box8141_14_gram71_leftRows.map Grid.ofRows
theorem box8141_14_gram71_left_eq : splitChild? row8141Orientation.signs box8141_14_gram71_run0 0 0 1 9 (163044582532407) false = box8141_14_gram71_left := by decide +kernel

def box8141_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram71_run0 0 0 1 9 (163044582532407) true).map Grid.toRows)
def box8141_14_gram71_right : Option (Grid 12) := box8141_14_gram71_rightRows.map Grid.ofRows
theorem box8141_14_gram71_right_eq : splitChild? row8141Orientation.signs box8141_14_gram71_run0 0 0 1 9 (163044582532407) true = box8141_14_gram71_right := by decide +kernel

def box8141_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram71_left.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_14_gram72_run0 : Option (Grid 12) := box8141_14_gram72_run0Rows.map Grid.ofRows
theorem box8141_14_gram72_run0_eq : (box8141_14_gram71_left.bind (run row8141Orientation.signs 1 0x5194)) = box8141_14_gram72_run0 := by decide +kernel

theorem box8141_14_gram72_run : box8141_14_gram71_left.bind (run row8141Orientation.signs 1 0x5194) = box8141_14_gram72_run0 :=
  box8141_14_gram72_run0_eq

def box8141_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram72_run0 0 0 1 7 (52097212229395) false).map Grid.toRows)
def box8141_14_gram72_left : Option (Grid 12) := box8141_14_gram72_leftRows.map Grid.ofRows
theorem box8141_14_gram72_left_eq : splitChild? row8141Orientation.signs box8141_14_gram72_run0 0 0 1 7 (52097212229395) false = box8141_14_gram72_left := by decide +kernel

def box8141_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram72_run0 0 0 1 7 (52097212229395) true).map Grid.toRows)
def box8141_14_gram72_right : Option (Grid 12) := box8141_14_gram72_rightRows.map Grid.ofRows
theorem box8141_14_gram72_right_eq : splitChild? row8141Orientation.signs box8141_14_gram72_run0 0 0 1 7 (52097212229395) true = box8141_14_gram72_right := by decide +kernel

theorem box8141_14_gram73_run : box8141_14_gram72_left.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram72_left :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram72_left

def box8141_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram72_left 0 0 1 9 (143675850569168) false).map Grid.toRows)
def box8141_14_gram73_left : Option (Grid 12) := box8141_14_gram73_leftRows.map Grid.ofRows
theorem box8141_14_gram73_left_eq : splitChild? row8141Orientation.signs box8141_14_gram72_left 0 0 1 9 (143675850569168) false = box8141_14_gram73_left := by decide +kernel

def box8141_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram72_left 0 0 1 9 (143675850569168) true).map Grid.toRows)
def box8141_14_gram73_right : Option (Grid 12) := box8141_14_gram73_rightRows.map Grid.ofRows
theorem box8141_14_gram73_right_eq : splitChild? row8141Orientation.signs box8141_14_gram72_left 0 0 1 9 (143675850569168) true = box8141_14_gram73_right := by decide +kernel

def box8141_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram72_right.bind (run row8141Orientation.signs 2 0xb1977031))).map Grid.toRows)
def box8141_14_gram104_run0 : Option (Grid 12) := box8141_14_gram104_run0Rows.map Grid.ofRows
theorem box8141_14_gram104_run0_eq : (box8141_14_gram72_right.bind (run row8141Orientation.signs 2 0xb1977031)) = box8141_14_gram104_run0 := by decide +kernel

theorem box8141_14_gram104_run : box8141_14_gram72_right.bind (run row8141Orientation.signs 2 0xb1977031) = box8141_14_gram104_run0 :=
  box8141_14_gram104_run0_eq

def box8141_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram104_run0 0 0 1 9 (143675850569168) false).map Grid.toRows)
def box8141_14_gram104_left : Option (Grid 12) := box8141_14_gram104_leftRows.map Grid.ofRows
theorem box8141_14_gram104_left_eq : splitChild? row8141Orientation.signs box8141_14_gram104_run0 0 0 1 9 (143675850569168) false = box8141_14_gram104_left := by decide +kernel

def box8141_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram104_run0 0 0 1 9 (143675850569168) true).map Grid.toRows)
def box8141_14_gram104_right : Option (Grid 12) := box8141_14_gram104_rightRows.map Grid.ofRows
theorem box8141_14_gram104_right_eq : splitChild? row8141Orientation.signs box8141_14_gram104_run0 0 0 1 9 (143675850569168) true = box8141_14_gram104_right := by decide +kernel

def box8141_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram104_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
def box8141_14_gram105_run0 : Option (Grid 12) := box8141_14_gram105_run0Rows.map Grid.ofRows
theorem box8141_14_gram105_run0_eq : (box8141_14_gram104_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_14_gram105_run0 := by decide +kernel

theorem box8141_14_gram105_run : box8141_14_gram104_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_14_gram105_run0 :=
  box8141_14_gram105_run0_eq

def box8141_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram105_run0 0 0 1 7 (63756637214737) false).map Grid.toRows)
def box8141_14_gram105_left : Option (Grid 12) := box8141_14_gram105_leftRows.map Grid.ofRows
theorem box8141_14_gram105_left_eq : splitChild? row8141Orientation.signs box8141_14_gram105_run0 0 0 1 7 (63756637214737) false = box8141_14_gram105_left := by decide +kernel

def box8141_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram105_run0 0 0 1 7 (63756637214737) true).map Grid.toRows)
def box8141_14_gram105_right : Option (Grid 12) := box8141_14_gram105_rightRows.map Grid.ofRows
theorem box8141_14_gram105_right_eq : splitChild? row8141Orientation.signs box8141_14_gram105_run0 0 0 1 7 (63756637214737) true = box8141_14_gram105_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
