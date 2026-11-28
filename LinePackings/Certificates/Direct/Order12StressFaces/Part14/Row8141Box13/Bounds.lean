module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box8141_13_start : Option (Grid 12) := box8141_13_startRows.map Grid.ofRows
theorem box8141_13_start_eq : (some (angleStart row8141Pattern row8141Cuts (208590549928640, 208959985835573))) = box8141_13_start := by decide +kernel

def box8141_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_start.bind (run row8141Orientation.signs 12 0x4021214085ba87b985b9b498729496748374a17491429042))).map Grid.toRows)
def box8141_13_gram0_run0 : Option (Grid 12) := box8141_13_gram0_run0Rows.map Grid.ofRows
theorem box8141_13_gram0_run0_eq : (box8141_13_start.bind (run row8141Orientation.signs 12 0x4021214085ba87b985b9b498729496748374a17491429042)) = box8141_13_gram0_run0 := by decide +kernel

theorem box8141_13_gram0_run : box8141_13_start.bind (run row8141Orientation.signs 12 0x4021214085ba87b985b9b498729496748374a17491429042) = box8141_13_gram0_run0 :=
  box8141_13_gram0_run0_eq

def box8141_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram0_run0 0 0 1 9 (123543426678055) false).map Grid.toRows)
def box8141_13_gram0_left : Option (Grid 12) := box8141_13_gram0_leftRows.map Grid.ofRows
theorem box8141_13_gram0_left_eq : splitChild? row8141Orientation.signs box8141_13_gram0_run0 0 0 1 9 (123543426678055) false = box8141_13_gram0_left := by decide +kernel

def box8141_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram0_run0 0 0 1 9 (123543426678055) true).map Grid.toRows)
def box8141_13_gram0_right : Option (Grid 12) := box8141_13_gram0_rightRows.map Grid.ofRows
theorem box8141_13_gram0_right_eq : splitChild? row8141Orientation.signs box8141_13_gram0_run0 0 0 1 9 (123543426678055) true = box8141_13_gram0_right := by decide +kernel

def box8141_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b776b996b776b996b776b98194))).map Grid.toRows)
def box8141_13_gram1_run0 : Option (Grid 12) := box8141_13_gram1_run0Rows.map Grid.ofRows
theorem box8141_13_gram1_run0_eq : (box8141_13_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b776b996b776b996b776b98194)) = box8141_13_gram1_run0 := by decide +kernel

theorem box8141_13_gram1_run : box8141_13_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b776b996b776b996b776b98194) = box8141_13_gram1_run0 :=
  box8141_13_gram1_run0_eq

def box8141_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram1_run0 0 0 1 7 (82138144406005) false).map Grid.toRows)
def box8141_13_gram1_left : Option (Grid 12) := box8141_13_gram1_leftRows.map Grid.ofRows
theorem box8141_13_gram1_left_eq : splitChild? row8141Orientation.signs box8141_13_gram1_run0 0 0 1 7 (82138144406005) false = box8141_13_gram1_left := by decide +kernel

def box8141_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram1_run0 0 0 1 7 (82138144406005) true).map Grid.toRows)
def box8141_13_gram1_right : Option (Grid 12) := box8141_13_gram1_rightRows.map Grid.ofRows
theorem box8141_13_gram1_right_eq : splitChild? row8141Orientation.signs box8141_13_gram1_run0 0 0 1 7 (82138144406005) true = box8141_13_gram1_right := by decide +kernel

def box8141_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174))).map Grid.toRows)
def box8141_13_gram25_run0 : Option (Grid 12) := box8141_13_gram25_run0Rows.map Grid.ofRows
theorem box8141_13_gram25_run0_eq : (box8141_13_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174)) = box8141_13_gram25_run0 := by decide +kernel

theorem box8141_13_gram25_run : box8141_13_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174) = box8141_13_gram25_run0 :=
  box8141_13_gram25_run0_eq

def box8141_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram25_run0 0 0 1 9 (83946102410897) false).map Grid.toRows)
def box8141_13_gram25_left : Option (Grid 12) := box8141_13_gram25_leftRows.map Grid.ofRows
theorem box8141_13_gram25_left_eq : splitChild? row8141Orientation.signs box8141_13_gram25_run0 0 0 1 9 (83946102410897) false = box8141_13_gram25_left := by decide +kernel

def box8141_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram25_run0 0 0 1 9 (83946102410897) true).map Grid.toRows)
def box8141_13_gram25_right : Option (Grid 12) := box8141_13_gram25_rightRows.map Grid.ofRows
theorem box8141_13_gram25_right_eq : splitChild? row8141Orientation.signs box8141_13_gram25_run0 0 0 1 9 (83946102410897) true = box8141_13_gram25_right := by decide +kernel

def box8141_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram25_right.bind (run row8141Orientation.signs 3 0xb198b1945194))).map Grid.toRows)
def box8141_13_gram27_run0 : Option (Grid 12) := box8141_13_gram27_run0Rows.map Grid.ofRows
theorem box8141_13_gram27_run0_eq : (box8141_13_gram25_right.bind (run row8141Orientation.signs 3 0xb198b1945194)) = box8141_13_gram27_run0 := by decide +kernel

theorem box8141_13_gram27_run : box8141_13_gram25_right.bind (run row8141Orientation.signs 3 0xb198b1945194) = box8141_13_gram27_run0 :=
  box8141_13_gram27_run0_eq

def box8141_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram27_run0 0 0 1 7 (107247178699424) false).map Grid.toRows)
def box8141_13_gram27_left : Option (Grid 12) := box8141_13_gram27_leftRows.map Grid.ofRows
theorem box8141_13_gram27_left_eq : splitChild? row8141Orientation.signs box8141_13_gram27_run0 0 0 1 7 (107247178699424) false = box8141_13_gram27_left := by decide +kernel

def box8141_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram27_run0 0 0 1 7 (107247178699424) true).map Grid.toRows)
def box8141_13_gram27_right : Option (Grid 12) := box8141_13_gram27_rightRows.map Grid.ofRows
theorem box8141_13_gram27_right_eq : splitChild? row8141Orientation.signs box8141_13_gram27_run0 0 0 1 7 (107247178699424) true = box8141_13_gram27_right := by decide +kernel

def box8141_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram27_left.bind (run row8141Orientation.signs 5 0x32108041437190717031))).map Grid.toRows)
def box8141_13_gram28_run0 : Option (Grid 12) := box8141_13_gram28_run0Rows.map Grid.ofRows
theorem box8141_13_gram28_run0_eq : (box8141_13_gram27_left.bind (run row8141Orientation.signs 5 0x32108041437190717031)) = box8141_13_gram28_run0 := by decide +kernel

theorem box8141_13_gram28_run : box8141_13_gram27_left.bind (run row8141Orientation.signs 5 0x32108041437190717031) = box8141_13_gram28_run0 :=
  box8141_13_gram28_run0_eq

def box8141_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram28_run0 0 0 1 9 (103744764544476) false).map Grid.toRows)
def box8141_13_gram28_left : Option (Grid 12) := box8141_13_gram28_leftRows.map Grid.ofRows
theorem box8141_13_gram28_left_eq : splitChild? row8141Orientation.signs box8141_13_gram28_run0 0 0 1 9 (103744764544476) false = box8141_13_gram28_left := by decide +kernel

def box8141_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram28_run0 0 0 1 9 (103744764544476) true).map Grid.toRows)
def box8141_13_gram28_right : Option (Grid 12) := box8141_13_gram28_rightRows.map Grid.ofRows
theorem box8141_13_gram28_right_eq : splitChild? row8141Orientation.signs box8141_13_gram28_run0 0 0 1 9 (103744764544476) true = box8141_13_gram28_right := by decide +kernel

theorem box8141_13_gram52_run : box8141_13_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram0_right

def box8141_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram0_right 0 0 1 7 (75496026591664) false).map Grid.toRows)
def box8141_13_gram52_left : Option (Grid 12) := box8141_13_gram52_leftRows.map Grid.ofRows
theorem box8141_13_gram52_left_eq : splitChild? row8141Orientation.signs box8141_13_gram0_right 0 0 1 7 (75496026591664) false = box8141_13_gram52_left := by decide +kernel

def box8141_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram0_right 0 0 1 7 (75496026591664) true).map Grid.toRows)
def box8141_13_gram52_right : Option (Grid 12) := box8141_13_gram52_rightRows.map Grid.ofRows
theorem box8141_13_gram52_right_eq : splitChild? row8141Orientation.signs box8141_13_gram0_right 0 0 1 7 (75496026591664) true = box8141_13_gram52_right := by decide +kernel

def box8141_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram52_left.bind (run row8141Orientation.signs 2 0x76b93210))).map Grid.toRows)
def box8141_13_gram53_run0 : Option (Grid 12) := box8141_13_gram53_run0Rows.map Grid.ofRows
theorem box8141_13_gram53_run0_eq : (box8141_13_gram52_left.bind (run row8141Orientation.signs 2 0x76b93210)) = box8141_13_gram53_run0 := by decide +kernel

theorem box8141_13_gram53_run : box8141_13_gram52_left.bind (run row8141Orientation.signs 2 0x76b93210) = box8141_13_gram53_run0 :=
  box8141_13_gram53_run0_eq

def box8141_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram53_run0 0 0 1 9 (163140750945213) false).map Grid.toRows)
def box8141_13_gram53_left : Option (Grid 12) := box8141_13_gram53_leftRows.map Grid.ofRows
theorem box8141_13_gram53_left_eq : splitChild? row8141Orientation.signs box8141_13_gram53_run0 0 0 1 9 (163140750945213) false = box8141_13_gram53_left := by decide +kernel

def box8141_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram53_run0 0 0 1 9 (163140750945213) true).map Grid.toRows)
def box8141_13_gram53_right : Option (Grid 12) := box8141_13_gram53_rightRows.map Grid.ofRows
theorem box8141_13_gram53_right_eq : splitChild? row8141Orientation.signs box8141_13_gram53_run0 0 0 1 9 (163140750945213) true = box8141_13_gram53_right := by decide +kernel

def box8141_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram53_left.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_13_gram54_run0 : Option (Grid 12) := box8141_13_gram54_run0Rows.map Grid.ofRows
theorem box8141_13_gram54_run0_eq : (box8141_13_gram53_left.bind (run row8141Orientation.signs 1 0x5194)) = box8141_13_gram54_run0 := by decide +kernel

theorem box8141_13_gram54_run : box8141_13_gram53_left.bind (run row8141Orientation.signs 1 0x5194) = box8141_13_gram54_run0 :=
  box8141_13_gram54_run0_eq

def box8141_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram54_run0 0 0 1 7 (51589159346996) false).map Grid.toRows)
def box8141_13_gram54_left : Option (Grid 12) := box8141_13_gram54_leftRows.map Grid.ofRows
theorem box8141_13_gram54_left_eq : splitChild? row8141Orientation.signs box8141_13_gram54_run0 0 0 1 7 (51589159346996) false = box8141_13_gram54_left := by decide +kernel

def box8141_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram54_run0 0 0 1 7 (51589159346996) true).map Grid.toRows)
def box8141_13_gram54_right : Option (Grid 12) := box8141_13_gram54_rightRows.map Grid.ofRows
theorem box8141_13_gram54_right_eq : splitChild? row8141Orientation.signs box8141_13_gram54_run0 0 0 1 7 (51589159346996) true = box8141_13_gram54_right := by decide +kernel

theorem box8141_13_gram55_run : box8141_13_gram54_left.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram54_left :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram54_left

def box8141_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram54_left 0 0 1 9 (143342088811634) false).map Grid.toRows)
def box8141_13_gram55_left : Option (Grid 12) := box8141_13_gram55_leftRows.map Grid.ofRows
theorem box8141_13_gram55_left_eq : splitChild? row8141Orientation.signs box8141_13_gram54_left 0 0 1 9 (143342088811634) false = box8141_13_gram55_left := by decide +kernel

def box8141_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram54_left 0 0 1 9 (143342088811634) true).map Grid.toRows)
def box8141_13_gram55_right : Option (Grid 12) := box8141_13_gram55_rightRows.map Grid.ofRows
theorem box8141_13_gram55_right_eq : splitChild? row8141Orientation.signs box8141_13_gram54_left 0 0 1 9 (143342088811634) true = box8141_13_gram55_right := by decide +kernel

def box8141_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram54_right.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240b19740717031))).map Grid.toRows)
def box8141_13_gram82_run0 : Option (Grid 12) := box8141_13_gram82_run0Rows.map Grid.ofRows
theorem box8141_13_gram82_run0_eq : (box8141_13_gram54_right.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240b19740717031)) = box8141_13_gram82_run0 := by decide +kernel

theorem box8141_13_gram82_run : box8141_13_gram54_right.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240b19740717031) = box8141_13_gram82_run0 :=
  box8141_13_gram82_run0_eq

def box8141_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram82_run0 0 0 1 9 (143342088811634) false).map Grid.toRows)
def box8141_13_gram82_left : Option (Grid 12) := box8141_13_gram82_leftRows.map Grid.ofRows
theorem box8141_13_gram82_left_eq : splitChild? row8141Orientation.signs box8141_13_gram82_run0 0 0 1 9 (143342088811634) false = box8141_13_gram82_left := by decide +kernel

def box8141_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram82_run0 0 0 1 9 (143342088811634) true).map Grid.toRows)
def box8141_13_gram82_right : Option (Grid 12) := box8141_13_gram82_rightRows.map Grid.ofRows
theorem box8141_13_gram82_right_eq : splitChild? row8141Orientation.signs box8141_13_gram82_run0 0 0 1 9 (143342088811634) true = box8141_13_gram82_right := by decide +kernel

def box8141_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram82_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
def box8141_13_gram83_run0 : Option (Grid 12) := box8141_13_gram83_run0Rows.map Grid.ofRows
theorem box8141_13_gram83_run0_eq : (box8141_13_gram82_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_13_gram83_run0 := by decide +kernel

theorem box8141_13_gram83_run : box8141_13_gram82_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_13_gram83_run0 :=
  box8141_13_gram83_run0_eq

def box8141_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram83_run0 0 0 1 7 (63542592969330) false).map Grid.toRows)
def box8141_13_gram83_left : Option (Grid 12) := box8141_13_gram83_leftRows.map Grid.ofRows
theorem box8141_13_gram83_left_eq : splitChild? row8141Orientation.signs box8141_13_gram83_run0 0 0 1 7 (63542592969330) false = box8141_13_gram83_left := by decide +kernel

def box8141_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram83_run0 0 0 1 7 (63542592969330) true).map Grid.toRows)
def box8141_13_gram83_right : Option (Grid 12) := box8141_13_gram83_rightRows.map Grid.ofRows
theorem box8141_13_gram83_right_eq : splitChild? row8141Orientation.signs box8141_13_gram83_run0 0 0 1 7 (63542592969330) true = box8141_13_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
