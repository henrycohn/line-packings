module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box18909_15_start : Option (Grid 12) := box18909_15_startRows.map Grid.ofRows
theorem box18909_15_start_eq : (some (angleStart row18909Pattern row18909Cuts (209329421742506, 209698857649439))) = box18909_15_start := by decide +kernel

def box18909_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_start.bind (run row18909Orientation.signs 9 0x2130215332102153a9719571a47121303210))).map Grid.toRows)
def box18909_15_gram0_run0 : Option (Grid 12) := box18909_15_gram0_run0Rows.map Grid.ofRows
theorem box18909_15_gram0_run0_eq : (box18909_15_start.bind (run row18909Orientation.signs 9 0x2130215332102153a9719571a47121303210)) = box18909_15_gram0_run0 := by decide +kernel

theorem box18909_15_gram0_run : box18909_15_start.bind (run row18909Orientation.signs 9 0x2130215332102153a9719571a47121303210) = box18909_15_gram0_run0 :=
  box18909_15_gram0_run0_eq

def box18909_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram0_run0 0 0 5 9 (72684658459924) false).map Grid.toRows)
def box18909_15_gram0_left : Option (Grid 12) := box18909_15_gram0_leftRows.map Grid.ofRows
theorem box18909_15_gram0_left_eq : splitChild? row18909Orientation.signs box18909_15_gram0_run0 0 0 5 9 (72684658459924) false = box18909_15_gram0_left := by decide +kernel

def box18909_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram0_run0 0 0 5 9 (72684658459924) true).map Grid.toRows)
def box18909_15_gram0_right : Option (Grid 12) := box18909_15_gram0_rightRows.map Grid.ofRows
theorem box18909_15_gram0_right_eq : splitChild? row18909Orientation.signs box18909_15_gram0_run0 0 0 5 9 (72684658459924) true = box18909_15_gram0_right := by decide +kernel

def box18909_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram0_left.bind (run row18909Orientation.signs 19 0x3210725321536052502182302130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box18909_15_gram1_run0 : Option (Grid 12) := box18909_15_gram1_run0Rows.map Grid.ofRows
theorem box18909_15_gram1_run0_eq : (box18909_15_gram0_left.bind (run row18909Orientation.signs 19 0x3210725321536052502182302130321021532130321021532130321021533210215321303210)) = box18909_15_gram1_run0 := by decide +kernel

theorem box18909_15_gram1_run : box18909_15_gram0_left.bind (run row18909Orientation.signs 19 0x3210725321536052502182302130321021532130321021532130321021533210215321303210) = box18909_15_gram1_run0 :=
  box18909_15_gram1_run0_eq

def box18909_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram1_run0 0 0 3 9 (-102386051788216) false).map Grid.toRows)
def box18909_15_gram1_left : Option (Grid 12) := box18909_15_gram1_leftRows.map Grid.ofRows
theorem box18909_15_gram1_left_eq : splitChild? row18909Orientation.signs box18909_15_gram1_run0 0 0 3 9 (-102386051788216) false = box18909_15_gram1_left := by decide +kernel

def box18909_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram1_run0 0 0 3 9 (-102386051788216) true).map Grid.toRows)
def box18909_15_gram1_right : Option (Grid 12) := box18909_15_gram1_rightRows.map Grid.ofRows
theorem box18909_15_gram1_right_eq : splitChild? row18909Orientation.signs box18909_15_gram1_run0 0 0 3 9 (-102386051788216) true = box18909_15_gram1_right := by decide +kernel

def box18909_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
def box18909_15_gram2_run0 : Option (Grid 12) := box18909_15_gram2_run0Rows.map Grid.ofRows
theorem box18909_15_gram2_run0_eq : (box18909_15_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_15_gram2_run0 := by decide +kernel

theorem box18909_15_gram2_run : box18909_15_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_15_gram2_run0 :=
  box18909_15_gram2_run0_eq

def box18909_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram2_run0 0 0 1 9 (74550738097320) false).map Grid.toRows)
def box18909_15_gram2_left : Option (Grid 12) := box18909_15_gram2_leftRows.map Grid.ofRows
theorem box18909_15_gram2_left_eq : splitChild? row18909Orientation.signs box18909_15_gram2_run0 0 0 1 9 (74550738097320) false = box18909_15_gram2_left := by decide +kernel

def box18909_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram2_run0 0 0 1 9 (74550738097320) true).map Grid.toRows)
def box18909_15_gram2_right : Option (Grid 12) := box18909_15_gram2_rightRows.map Grid.ofRows
theorem box18909_15_gram2_right_eq : splitChild? row18909Orientation.signs box18909_15_gram2_run0 0 0 1 9 (74550738097320) true = box18909_15_gram2_right := by decide +kernel

theorem box18909_15_gram3_run : box18909_15_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram2_left

def box18909_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram2_left 0 0 5 9 (32233552038280) false).map Grid.toRows)
def box18909_15_gram3_left : Option (Grid 12) := box18909_15_gram3_leftRows.map Grid.ofRows
theorem box18909_15_gram3_left_eq : splitChild? row18909Orientation.signs box18909_15_gram2_left 0 0 5 9 (32233552038280) false = box18909_15_gram3_left := by decide +kernel

def box18909_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram2_left 0 0 5 9 (32233552038280) true).map Grid.toRows)
def box18909_15_gram3_right : Option (Grid 12) := box18909_15_gram3_rightRows.map Grid.ofRows
theorem box18909_15_gram3_right_eq : splitChild? row18909Orientation.signs box18909_15_gram2_left 0 0 5 9 (32233552038280) true = box18909_15_gram3_right := by decide +kernel

theorem box18909_15_gram29_run : box18909_15_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram1_right

def box18909_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram1_right 0 0 5 9 (6727392852417) false).map Grid.toRows)
def box18909_15_gram29_left : Option (Grid 12) := box18909_15_gram29_leftRows.map Grid.ofRows
theorem box18909_15_gram29_left_eq : splitChild? row18909Orientation.signs box18909_15_gram1_right 0 0 5 9 (6727392852417) false = box18909_15_gram29_left := by decide +kernel

def box18909_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram1_right 0 0 5 9 (6727392852417) true).map Grid.toRows)
def box18909_15_gram29_right : Option (Grid 12) := box18909_15_gram29_rightRows.map Grid.ofRows
theorem box18909_15_gram29_right_eq : splitChild? row18909Orientation.signs box18909_15_gram1_right 0 0 5 9 (6727392852417) true = box18909_15_gram29_right := by decide +kernel

def box18909_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram29_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175))).map Grid.toRows)
def box18909_15_gram30_run0 : Option (Grid 12) := box18909_15_gram30_run0Rows.map Grid.ofRows
theorem box18909_15_gram30_run0_eq : (box18909_15_gram29_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175)) = box18909_15_gram30_run0 := by decide +kernel

theorem box18909_15_gram30_run : box18909_15_gram29_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175) = box18909_15_gram30_run0 :=
  box18909_15_gram30_run0_eq

def box18909_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram30_run0 0 0 1 9 (63616642937699) false).map Grid.toRows)
def box18909_15_gram30_left : Option (Grid 12) := box18909_15_gram30_leftRows.map Grid.ofRows
theorem box18909_15_gram30_left_eq : splitChild? row18909Orientation.signs box18909_15_gram30_run0 0 0 1 9 (63616642937699) false = box18909_15_gram30_left := by decide +kernel

def box18909_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram30_run0 0 0 1 9 (63616642937699) true).map Grid.toRows)
def box18909_15_gram30_right : Option (Grid 12) := box18909_15_gram30_rightRows.map Grid.ofRows
theorem box18909_15_gram30_right_eq : splitChild? row18909Orientation.signs box18909_15_gram30_run0 0 0 1 9 (63616642937699) true = box18909_15_gram30_right := by decide +kernel

def box18909_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram30_left.bind (run row18909Orientation.signs 8 0x93752153539121303210937521535391))).map Grid.toRows)
def box18909_15_gram31_run0 : Option (Grid 12) := box18909_15_gram31_run0Rows.map Grid.ofRows
theorem box18909_15_gram31_run0_eq : (box18909_15_gram30_left.bind (run row18909Orientation.signs 8 0x93752153539121303210937521535391)) = box18909_15_gram31_run0 := by decide +kernel

theorem box18909_15_gram31_run : box18909_15_gram30_left.bind (run row18909Orientation.signs 8 0x93752153539121303210937521535391) = box18909_15_gram31_run0 :=
  box18909_15_gram31_run0_eq

def box18909_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram31_run0 0 0 5 9 (-26251239951336) false).map Grid.toRows)
def box18909_15_gram31_left : Option (Grid 12) := box18909_15_gram31_leftRows.map Grid.ofRows
theorem box18909_15_gram31_left_eq : splitChild? row18909Orientation.signs box18909_15_gram31_run0 0 0 5 9 (-26251239951336) false = box18909_15_gram31_left := by decide +kernel

def box18909_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram31_run0 0 0 5 9 (-26251239951336) true).map Grid.toRows)
def box18909_15_gram31_right : Option (Grid 12) := box18909_15_gram31_rightRows.map Grid.ofRows
theorem box18909_15_gram31_right_eq : splitChild? row18909Orientation.signs box18909_15_gram31_run0 0 0 5 9 (-26251239951336) true = box18909_15_gram31_right := by decide +kernel

def box18909_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram31_right.bind (run row18909Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
def box18909_15_gram37_run0 : Option (Grid 12) := box18909_15_gram37_run0Rows.map Grid.ofRows
theorem box18909_15_gram37_run0_eq : (box18909_15_gram31_right.bind (run row18909Orientation.signs 5 0x21303210215321303210)) = box18909_15_gram37_run0 := by decide +kernel

theorem box18909_15_gram37_run : box18909_15_gram31_right.bind (run row18909Orientation.signs 5 0x21303210215321303210) = box18909_15_gram37_run0 :=
  box18909_15_gram37_run0_eq

def box18909_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram37_run0 0 0 3 9 (-69936598916835) false).map Grid.toRows)
def box18909_15_gram37_left : Option (Grid 12) := box18909_15_gram37_leftRows.map Grid.ofRows
theorem box18909_15_gram37_left_eq : splitChild? row18909Orientation.signs box18909_15_gram37_run0 0 0 3 9 (-69936598916835) false = box18909_15_gram37_left := by decide +kernel

def box18909_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram37_run0 0 0 3 9 (-69936598916835) true).map Grid.toRows)
def box18909_15_gram37_right : Option (Grid 12) := box18909_15_gram37_rightRows.map Grid.ofRows
theorem box18909_15_gram37_right_eq : splitChild? row18909Orientation.signs box18909_15_gram37_run0 0 0 3 9 (-69936598916835) true = box18909_15_gram37_right := by decide +kernel

theorem box18909_15_gram65_run : box18909_15_gram29_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram29_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram29_right

def box18909_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram29_right 0 0 1 9 (86665236562250) false).map Grid.toRows)
def box18909_15_gram65_left : Option (Grid 12) := box18909_15_gram65_leftRows.map Grid.ofRows
theorem box18909_15_gram65_left_eq : splitChild? row18909Orientation.signs box18909_15_gram29_right 0 0 1 9 (86665236562250) false = box18909_15_gram65_left := by decide +kernel

def box18909_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram29_right 0 0 1 9 (86665236562250) true).map Grid.toRows)
def box18909_15_gram65_right : Option (Grid 12) := box18909_15_gram65_rightRows.map Grid.ofRows
theorem box18909_15_gram65_right_eq : splitChild? row18909Orientation.signs box18909_15_gram29_right 0 0 1 9 (86665236562250) true = box18909_15_gram65_right := by decide +kernel

theorem box18909_15_gram66_run : box18909_15_gram65_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram65_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram65_left

def box18909_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram65_left 0 0 3 9 (-66131211870909) false).map Grid.toRows)
def box18909_15_gram66_left : Option (Grid 12) := box18909_15_gram66_leftRows.map Grid.ofRows
theorem box18909_15_gram66_left_eq : splitChild? row18909Orientation.signs box18909_15_gram65_left 0 0 3 9 (-66131211870909) false = box18909_15_gram66_left := by decide +kernel

def box18909_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram65_left 0 0 3 9 (-66131211870909) true).map Grid.toRows)
def box18909_15_gram66_right : Option (Grid 12) := box18909_15_gram66_rightRows.map Grid.ofRows
theorem box18909_15_gram66_right_eq : splitChild? row18909Orientation.signs box18909_15_gram65_left 0 0 3 9 (-66131211870909) true = box18909_15_gram66_right := by decide +kernel

def box18909_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram66_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_15_gram67_run0 : Option (Grid 12) := box18909_15_gram67_run0Rows.map Grid.ofRows
theorem box18909_15_gram67_run0_eq : (box18909_15_gram66_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_15_gram67_run0 := by decide +kernel

theorem box18909_15_gram67_run : box18909_15_gram66_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_15_gram67_run0 :=
  box18909_15_gram67_run0_eq

def box18909_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_run0 0 0 5 9 (39706025656170) false).map Grid.toRows)
def box18909_15_gram67_left : Option (Grid 12) := box18909_15_gram67_leftRows.map Grid.ofRows
theorem box18909_15_gram67_left_eq : splitChild? row18909Orientation.signs box18909_15_gram67_run0 0 0 5 9 (39706025656170) false = box18909_15_gram67_left := by decide +kernel

def box18909_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_run0 0 0 5 9 (39706025656170) true).map Grid.toRows)
def box18909_15_gram67_right : Option (Grid 12) := box18909_15_gram67_rightRows.map Grid.ofRows
theorem box18909_15_gram67_right_eq : splitChild? row18909Orientation.signs box18909_15_gram67_run0 0 0 5 9 (39706025656170) true = box18909_15_gram67_right := by decide +kernel

theorem box18909_15_gram122_run : box18909_15_gram66_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram66_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram66_right

def box18909_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram66_right 0 0 5 9 (39706025656170) false).map Grid.toRows)
def box18909_15_gram122_left : Option (Grid 12) := box18909_15_gram122_leftRows.map Grid.ofRows
theorem box18909_15_gram122_left_eq : splitChild? row18909Orientation.signs box18909_15_gram66_right 0 0 5 9 (39706025656170) false = box18909_15_gram122_left := by decide +kernel

def box18909_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram66_right 0 0 5 9 (39706025656170) true).map Grid.toRows)
def box18909_15_gram122_right : Option (Grid 12) := box18909_15_gram122_rightRows.map Grid.ofRows
theorem box18909_15_gram122_right_eq : splitChild? row18909Orientation.signs box18909_15_gram66_right 0 0 5 9 (39706025656170) true = box18909_15_gram122_right := by decide +kernel

def box18909_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram0_right.bind (run row18909Orientation.signs 24 0x502182302130321021532130321021536052502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_15_gram180_run0 : Option (Grid 12) := box18909_15_gram180_run0Rows.map Grid.ofRows
theorem box18909_15_gram180_run0_eq : (box18909_15_gram0_right.bind (run row18909Orientation.signs 24 0x502182302130321021532130321021536052502121303210215321303210215321303210215321303210215321303210)) = box18909_15_gram180_run0 := by decide +kernel

theorem box18909_15_gram180_run : box18909_15_gram0_right.bind (run row18909Orientation.signs 24 0x502182302130321021532130321021536052502121303210215321303210215321303210215321303210215321303210) = box18909_15_gram180_run0 :=
  box18909_15_gram180_run0_eq

def box18909_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram180_run0 0 0 3 9 (-119787614801521) false).map Grid.toRows)
def box18909_15_gram180_left : Option (Grid 12) := box18909_15_gram180_leftRows.map Grid.ofRows
theorem box18909_15_gram180_left_eq : splitChild? row18909Orientation.signs box18909_15_gram180_run0 0 0 3 9 (-119787614801521) false = box18909_15_gram180_left := by decide +kernel

def box18909_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram180_run0 0 0 3 9 (-119787614801521) true).map Grid.toRows)
def box18909_15_gram180_right : Option (Grid 12) := box18909_15_gram180_rightRows.map Grid.ofRows
theorem box18909_15_gram180_right_eq : splitChild? row18909Orientation.signs box18909_15_gram180_run0 0 0 3 9 (-119787614801521) true = box18909_15_gram180_right := by decide +kernel

theorem box18909_15_gram206_run : box18909_15_gram180_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram180_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram180_right

def box18909_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram180_right 0 0 5 9 (133240307177726) false).map Grid.toRows)
def box18909_15_gram206_left : Option (Grid 12) := box18909_15_gram206_leftRows.map Grid.ofRows
theorem box18909_15_gram206_left_eq : splitChild? row18909Orientation.signs box18909_15_gram180_right 0 0 5 9 (133240307177726) false = box18909_15_gram206_left := by decide +kernel

def box18909_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram180_right 0 0 5 9 (133240307177726) true).map Grid.toRows)
def box18909_15_gram206_right : Option (Grid 12) := box18909_15_gram206_rightRows.map Grid.ofRows
theorem box18909_15_gram206_right_eq : splitChild? row18909Orientation.signs box18909_15_gram180_right 0 0 5 9 (133240307177726) true = box18909_15_gram206_right := by decide +kernel

theorem box18909_15_gram207_run : box18909_15_gram206_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram206_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram206_left

def box18909_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram206_left 0 0 1 9 (86665236562250) false).map Grid.toRows)
def box18909_15_gram207_left : Option (Grid 12) := box18909_15_gram207_leftRows.map Grid.ofRows
theorem box18909_15_gram207_left_eq : splitChild? row18909Orientation.signs box18909_15_gram206_left 0 0 1 9 (86665236562250) false = box18909_15_gram207_left := by decide +kernel

def box18909_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram206_left 0 0 1 9 (86665236562250) true).map Grid.toRows)
def box18909_15_gram207_right : Option (Grid 12) := box18909_15_gram207_rightRows.map Grid.ofRows
theorem box18909_15_gram207_right_eq : splitChild? row18909Orientation.signs box18909_15_gram206_left 0 0 1 9 (86665236562250) true = box18909_15_gram207_right := by decide +kernel

theorem box18909_15_gram208_run : box18909_15_gram207_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram207_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram207_left

def box18909_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram207_left 0 0 3 9 (-74831993377562) false).map Grid.toRows)
def box18909_15_gram208_left : Option (Grid 12) := box18909_15_gram208_leftRows.map Grid.ofRows
theorem box18909_15_gram208_left_eq : splitChild? row18909Orientation.signs box18909_15_gram207_left 0 0 3 9 (-74831993377562) false = box18909_15_gram208_left := by decide +kernel

def box18909_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram207_left 0 0 3 9 (-74831993377562) true).map Grid.toRows)
def box18909_15_gram208_right : Option (Grid 12) := box18909_15_gram208_rightRows.map Grid.ofRows
theorem box18909_15_gram208_right_eq : splitChild? row18909Orientation.signs box18909_15_gram207_left 0 0 3 9 (-74831993377562) true = box18909_15_gram208_right := by decide +kernel

theorem box18909_15_gram209_run : box18909_15_gram208_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram208_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram208_left

def box18909_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram208_left 0 0 5 9 (102962482818825) false).map Grid.toRows)
def box18909_15_gram209_left : Option (Grid 12) := box18909_15_gram209_leftRows.map Grid.ofRows
theorem box18909_15_gram209_left_eq : splitChild? row18909Orientation.signs box18909_15_gram208_left 0 0 5 9 (102962482818825) false = box18909_15_gram209_left := by decide +kernel

def box18909_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram208_left 0 0 5 9 (102962482818825) true).map Grid.toRows)
def box18909_15_gram209_right : Option (Grid 12) := box18909_15_gram209_rightRows.map Grid.ofRows
theorem box18909_15_gram209_right_eq : splitChild? row18909Orientation.signs box18909_15_gram208_left 0 0 5 9 (102962482818825) true = box18909_15_gram209_right := by decide +kernel

def box18909_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram209_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_15_gram210_run0 : Option (Grid 12) := box18909_15_gram210_run0Rows.map Grid.ofRows
theorem box18909_15_gram210_run0_eq : (box18909_15_gram209_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_15_gram210_run0 := by decide +kernel

theorem box18909_15_gram210_run : box18909_15_gram209_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_15_gram210_run0 :=
  box18909_15_gram210_run0_eq

def box18909_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram210_run0 0 0 1 9 (58270804257926) false).map Grid.toRows)
def box18909_15_gram210_left : Option (Grid 12) := box18909_15_gram210_leftRows.map Grid.ofRows
theorem box18909_15_gram210_left_eq : splitChild? row18909Orientation.signs box18909_15_gram210_run0 0 0 1 9 (58270804257926) false = box18909_15_gram210_left := by decide +kernel

def box18909_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram210_run0 0 0 1 9 (58270804257926) true).map Grid.toRows)
def box18909_15_gram210_right : Option (Grid 12) := box18909_15_gram210_rightRows.map Grid.ofRows
theorem box18909_15_gram210_right_eq : splitChild? row18909Orientation.signs box18909_15_gram210_run0 0 0 1 9 (58270804257926) true = box18909_15_gram210_right := by decide +kernel

def box18909_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram210_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
def box18909_15_gram211_run0 : Option (Grid 12) := box18909_15_gram211_run0Rows.map Grid.ofRows
theorem box18909_15_gram211_run0_eq : (box18909_15_gram210_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_15_gram211_run0 := by decide +kernel

theorem box18909_15_gram211_run : box18909_15_gram210_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_15_gram211_run0 :=
  box18909_15_gram211_run0_eq

def box18909_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram211_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
def box18909_15_gram211_left : Option (Grid 12) := box18909_15_gram211_leftRows.map Grid.ofRows
theorem box18909_15_gram211_left_eq : splitChild? row18909Orientation.signs box18909_15_gram211_run0 0 0 3 9 (-97309804089542) false = box18909_15_gram211_left := by decide +kernel

def box18909_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram211_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
def box18909_15_gram211_right : Option (Grid 12) := box18909_15_gram211_rightRows.map Grid.ofRows
theorem box18909_15_gram211_right_eq : splitChild? row18909Orientation.signs box18909_15_gram211_run0 0 0 3 9 (-97309804089542) true = box18909_15_gram211_right := by decide +kernel

theorem box18909_15_gram241_run : box18909_15_gram209_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram209_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram209_right

def box18909_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram209_right 0 0 1 9 (58270804257926) false).map Grid.toRows)
def box18909_15_gram241_left : Option (Grid 12) := box18909_15_gram241_leftRows.map Grid.ofRows
theorem box18909_15_gram241_left_eq : splitChild? row18909Orientation.signs box18909_15_gram209_right 0 0 1 9 (58270804257926) false = box18909_15_gram241_left := by decide +kernel

def box18909_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram209_right 0 0 1 9 (58270804257926) true).map Grid.toRows)
def box18909_15_gram241_right : Option (Grid 12) := box18909_15_gram241_rightRows.map Grid.ofRows
theorem box18909_15_gram241_right_eq : splitChild? row18909Orientation.signs box18909_15_gram209_right 0 0 1 9 (58270804257926) true = box18909_15_gram241_right := by decide +kernel

def box18909_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram241_right.bind (run row18909Orientation.signs 2 0x74919051))).map Grid.toRows)
def box18909_15_gram247_run0 : Option (Grid 12) := box18909_15_gram247_run0Rows.map Grid.ofRows
theorem box18909_15_gram247_run0_eq : (box18909_15_gram241_right.bind (run row18909Orientation.signs 2 0x74919051)) = box18909_15_gram247_run0 := by decide +kernel

theorem box18909_15_gram247_run : box18909_15_gram241_right.bind (run row18909Orientation.signs 2 0x74919051) = box18909_15_gram247_run0 :=
  box18909_15_gram247_run0_eq

def box18909_15_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram247_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
def box18909_15_gram247_left : Option (Grid 12) := box18909_15_gram247_leftRows.map Grid.ofRows
theorem box18909_15_gram247_left_eq : splitChild? row18909Orientation.signs box18909_15_gram247_run0 0 0 3 9 (-97309804089542) false = box18909_15_gram247_left := by decide +kernel

def box18909_15_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram247_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
def box18909_15_gram247_right : Option (Grid 12) := box18909_15_gram247_rightRows.map Grid.ofRows
theorem box18909_15_gram247_right_eq : splitChild? row18909Orientation.signs box18909_15_gram247_run0 0 0 3 9 (-97309804089542) true = box18909_15_gram247_right := by decide +kernel

def box18909_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram207_right.bind (run row18909Orientation.signs 9 0x91747491917474919174749142519174a971))).map Grid.toRows)
def box18909_15_gram291_run0 : Option (Grid 12) := box18909_15_gram291_run0Rows.map Grid.ofRows
theorem box18909_15_gram291_run0_eq : (box18909_15_gram207_right.bind (run row18909Orientation.signs 9 0x91747491917474919174749142519174a971)) = box18909_15_gram291_run0 := by decide +kernel

theorem box18909_15_gram291_run : box18909_15_gram207_right.bind (run row18909Orientation.signs 9 0x91747491917474919174749142519174a971) = box18909_15_gram291_run0 :=
  box18909_15_gram291_run0_eq

def box18909_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram291_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
def box18909_15_gram291_left : Option (Grid 12) := box18909_15_gram291_leftRows.map Grid.ofRows
theorem box18909_15_gram291_left_eq : splitChild? row18909Orientation.signs box18909_15_gram291_run0 0 0 3 9 (-74831993377562) false = box18909_15_gram291_left := by decide +kernel

def box18909_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram291_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
def box18909_15_gram291_right : Option (Grid 12) := box18909_15_gram291_rightRows.map Grid.ofRows
theorem box18909_15_gram291_right_eq : splitChild? row18909Orientation.signs box18909_15_gram291_run0 0 0 3 9 (-74831993377562) true = box18909_15_gram291_right := by decide +kernel

theorem box18909_15_gram313_run : box18909_15_gram291_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram291_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram291_right

def box18909_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram291_right 0 0 5 9 (102962482818825) false).map Grid.toRows)
def box18909_15_gram313_left : Option (Grid 12) := box18909_15_gram313_leftRows.map Grid.ofRows
theorem box18909_15_gram313_left_eq : splitChild? row18909Orientation.signs box18909_15_gram291_right 0 0 5 9 (102962482818825) false = box18909_15_gram313_left := by decide +kernel

def box18909_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram291_right 0 0 5 9 (102962482818825) true).map Grid.toRows)
def box18909_15_gram313_right : Option (Grid 12) := box18909_15_gram313_rightRows.map Grid.ofRows
theorem box18909_15_gram313_right_eq : splitChild? row18909Orientation.signs box18909_15_gram291_right 0 0 5 9 (102962482818825) true = box18909_15_gram313_right := by decide +kernel

theorem box18909_15_gram329_run : box18909_15_gram313_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram313_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram313_right

def box18909_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram313_right 0 0 1 9 (111968264630948) false).map Grid.toRows)
def box18909_15_gram329_left : Option (Grid 12) := box18909_15_gram329_leftRows.map Grid.ofRows
theorem box18909_15_gram329_left_eq : splitChild? row18909Orientation.signs box18909_15_gram313_right 0 0 1 9 (111968264630948) false = box18909_15_gram329_left := by decide +kernel

def box18909_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram313_right 0 0 1 9 (111968264630948) true).map Grid.toRows)
def box18909_15_gram329_right : Option (Grid 12) := box18909_15_gram329_rightRows.map Grid.ofRows
theorem box18909_15_gram329_right_eq : splitChild? row18909Orientation.signs box18909_15_gram313_right 0 0 1 9 (111968264630948) true = box18909_15_gram329_right := by decide +kernel

theorem box18909_15_gram354_run : box18909_15_gram206_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram206_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram206_right

def box18909_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram206_right 0 0 1 9 (86665236562250) false).map Grid.toRows)
def box18909_15_gram354_left : Option (Grid 12) := box18909_15_gram354_leftRows.map Grid.ofRows
theorem box18909_15_gram354_left_eq : splitChild? row18909Orientation.signs box18909_15_gram206_right 0 0 1 9 (86665236562250) false = box18909_15_gram354_left := by decide +kernel

def box18909_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram206_right 0 0 1 9 (86665236562250) true).map Grid.toRows)
def box18909_15_gram354_right : Option (Grid 12) := box18909_15_gram354_rightRows.map Grid.ofRows
theorem box18909_15_gram354_right_eq : splitChild? row18909Orientation.signs box18909_15_gram206_right 0 0 1 9 (86665236562250) true = box18909_15_gram354_right := by decide +kernel

def box18909_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram354_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971))).map Grid.toRows)
def box18909_15_gram364_run0 : Option (Grid 12) := box18909_15_gram364_run0Rows.map Grid.ofRows
theorem box18909_15_gram364_run0_eq : (box18909_15_gram354_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971)) = box18909_15_gram364_run0 := by decide +kernel

theorem box18909_15_gram364_run : box18909_15_gram354_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971) = box18909_15_gram364_run0 :=
  box18909_15_gram364_run0_eq

def box18909_15_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram364_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
def box18909_15_gram364_left : Option (Grid 12) := box18909_15_gram364_leftRows.map Grid.ofRows
theorem box18909_15_gram364_left_eq : splitChild? row18909Orientation.signs box18909_15_gram364_run0 0 0 3 9 (-74831993377562) false = box18909_15_gram364_left := by decide +kernel

def box18909_15_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram364_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
def box18909_15_gram364_right : Option (Grid 12) := box18909_15_gram364_rightRows.map Grid.ofRows
theorem box18909_15_gram364_right_eq : splitChild? row18909Orientation.signs box18909_15_gram364_run0 0 0 3 9 (-74831993377562) true = box18909_15_gram364_right := by decide +kernel

def box18909_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram364_right.bind (run row18909Orientation.signs 4 0x6152659292539532))).map Grid.toRows)
def box18909_15_gram378_run0 : Option (Grid 12) := box18909_15_gram378_run0Rows.map Grid.ofRows
theorem box18909_15_gram378_run0_eq : (box18909_15_gram364_right.bind (run row18909Orientation.signs 4 0x6152659292539532)) = box18909_15_gram378_run0 := by decide +kernel

theorem box18909_15_gram378_run : box18909_15_gram364_right.bind (run row18909Orientation.signs 4 0x6152659292539532) = box18909_15_gram378_run0 :=
  box18909_15_gram378_run0_eq

def box18909_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram378_run0 0 0 5 9 (160774677143437) false).map Grid.toRows)
def box18909_15_gram378_left : Option (Grid 12) := box18909_15_gram378_leftRows.map Grid.ofRows
theorem box18909_15_gram378_left_eq : splitChild? row18909Orientation.signs box18909_15_gram378_run0 0 0 5 9 (160774677143437) false = box18909_15_gram378_left := by decide +kernel

def box18909_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram378_run0 0 0 5 9 (160774677143437) true).map Grid.toRows)
def box18909_15_gram378_right : Option (Grid 12) := box18909_15_gram378_rightRows.map Grid.ofRows
theorem box18909_15_gram378_right_eq : splitChild? row18909Orientation.signs box18909_15_gram378_run0 0 0 5 9 (160774677143437) true = box18909_15_gram378_right := by decide +kernel

def box18909_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram378_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
def box18909_15_gram379_run0 : Option (Grid 12) := box18909_15_gram379_run0Rows.map Grid.ofRows
theorem box18909_15_gram379_run0_eq : (box18909_15_gram378_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_15_gram379_run0 := by decide +kernel

theorem box18909_15_gram379_run : box18909_15_gram378_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_15_gram379_run0 :=
  box18909_15_gram379_run0_eq

def box18909_15_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram379_run0 0 0 1 9 (111968264630948) false).map Grid.toRows)
def box18909_15_gram379_left : Option (Grid 12) := box18909_15_gram379_leftRows.map Grid.ofRows
theorem box18909_15_gram379_left_eq : splitChild? row18909Orientation.signs box18909_15_gram379_run0 0 0 1 9 (111968264630948) false = box18909_15_gram379_left := by decide +kernel

def box18909_15_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram379_run0 0 0 1 9 (111968264630948) true).map Grid.toRows)
def box18909_15_gram379_right : Option (Grid 12) := box18909_15_gram379_rightRows.map Grid.ofRows
theorem box18909_15_gram379_right_eq : splitChild? row18909Orientation.signs box18909_15_gram379_run0 0 0 1 9 (111968264630948) true = box18909_15_gram379_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
