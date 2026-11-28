module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_29_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (209144703789039, 209329421742506)))).map Grid.toRows)
def box23860_29_start : Option (Grid 12) := box23860_29_startRows.map Grid.ofRows
theorem box23860_29_start_eq : (some (angleStart row23860Pattern row23860Cuts (209144703789039, 209329421742506))) = box23860_29_start := by decide +kernel

def box23860_29_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_start.bind (run row23860Orientation.signs 4 0x2153213032102153))).map Grid.toRows)
def box23860_29_gram0_run0 : Option (Grid 12) := box23860_29_gram0_run0Rows.map Grid.ofRows
theorem box23860_29_gram0_run0_eq : (box23860_29_start.bind (run row23860Orientation.signs 4 0x2153213032102153)) = box23860_29_gram0_run0 := by decide +kernel

theorem box23860_29_gram0_run : box23860_29_start.bind (run row23860Orientation.signs 4 0x2153213032102153) = box23860_29_gram0_run0 :=
  box23860_29_gram0_run0_eq

def box23860_29_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram0_run0 0 0 1 11 (114908075725405) false).map Grid.toRows)
def box23860_29_gram0_left : Option (Grid 12) := box23860_29_gram0_leftRows.map Grid.ofRows
theorem box23860_29_gram0_left_eq : splitChild? row23860Orientation.signs box23860_29_gram0_run0 0 0 1 11 (114908075725405) false = box23860_29_gram0_left := by decide +kernel

def box23860_29_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram0_run0 0 0 1 11 (114908075725405) true).map Grid.toRows)
def box23860_29_gram0_right : Option (Grid 12) := box23860_29_gram0_rightRows.map Grid.ofRows
theorem box23860_29_gram0_right_eq : splitChild? row23860Orientation.signs box23860_29_gram0_run0 0 0 1 11 (114908075725405) true = box23860_29_gram0_right := by decide +kernel

def box23860_29_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_29_gram1_run0 : Option (Grid 12) := box23860_29_gram1_run0Rows.map Grid.ofRows
theorem box23860_29_gram1_run0_eq : (box23860_29_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_29_gram1_run0 := by decide +kernel

theorem box23860_29_gram1_run : box23860_29_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_29_gram1_run0 :=
  box23860_29_gram1_run0_eq

def box23860_29_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram1_run0 0 0 1 11 (72117600194622) false).map Grid.toRows)
def box23860_29_gram1_left : Option (Grid 12) := box23860_29_gram1_leftRows.map Grid.ofRows
theorem box23860_29_gram1_left_eq : splitChild? row23860Orientation.signs box23860_29_gram1_run0 0 0 1 11 (72117600194622) false = box23860_29_gram1_left := by decide +kernel

def box23860_29_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram1_run0 0 0 1 11 (72117600194622) true).map Grid.toRows)
def box23860_29_gram1_right : Option (Grid 12) := box23860_29_gram1_rightRows.map Grid.ofRows
theorem box23860_29_gram1_right_eq : splitChild? row23860Orientation.signs box23860_29_gram1_run0 0 0 1 11 (72117600194622) true = box23860_29_gram1_right := by decide +kernel

theorem box23860_29_gram3_run : box23860_29_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_29_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_29_gram1_right

def box23860_29_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram1_right 0 0 0 5 (168470370032490) false).map Grid.toRows)
def box23860_29_gram3_left : Option (Grid 12) := box23860_29_gram3_leftRows.map Grid.ofRows
theorem box23860_29_gram3_left_eq : splitChild? row23860Orientation.signs box23860_29_gram1_right 0 0 0 5 (168470370032490) false = box23860_29_gram3_left := by decide +kernel

def box23860_29_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram1_right 0 0 0 5 (168470370032490) true).map Grid.toRows)
def box23860_29_gram3_right : Option (Grid 12) := box23860_29_gram3_rightRows.map Grid.ofRows
theorem box23860_29_gram3_right_eq : splitChild? row23860Orientation.signs box23860_29_gram1_right 0 0 0 5 (168470370032490) true = box23860_29_gram3_right := by decide +kernel

theorem box23860_29_gram5_run : box23860_29_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_29_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_29_gram3_right

def box23860_29_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram3_right 0 0 1 11 (93512837960013) false).map Grid.toRows)
def box23860_29_gram5_left : Option (Grid 12) := box23860_29_gram5_leftRows.map Grid.ofRows
theorem box23860_29_gram5_left_eq : splitChild? row23860Orientation.signs box23860_29_gram3_right 0 0 1 11 (93512837960013) false = box23860_29_gram5_left := by decide +kernel

def box23860_29_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram3_right 0 0 1 11 (93512837960013) true).map Grid.toRows)
def box23860_29_gram5_right : Option (Grid 12) := box23860_29_gram5_rightRows.map Grid.ofRows
theorem box23860_29_gram5_right_eq : splitChild? row23860Orientation.signs box23860_29_gram3_right 0 0 1 11 (93512837960013) true = box23860_29_gram5_right := by decide +kernel

def box23860_29_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_29_gram6_run0 : Option (Grid 12) := box23860_29_gram6_run0Rows.map Grid.ofRows
theorem box23860_29_gram6_run0_eq : (box23860_29_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_29_gram6_run0 := by decide +kernel

theorem box23860_29_gram6_run : box23860_29_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_29_gram6_run0 :=
  box23860_29_gram6_run0_eq

def box23860_29_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram6_run0 0 0 0 5 (188899895887498) false).map Grid.toRows)
def box23860_29_gram6_left : Option (Grid 12) := box23860_29_gram6_leftRows.map Grid.ofRows
theorem box23860_29_gram6_left_eq : splitChild? row23860Orientation.signs box23860_29_gram6_run0 0 0 0 5 (188899895887498) false = box23860_29_gram6_left := by decide +kernel

def box23860_29_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram6_run0 0 0 0 5 (188899895887498) true).map Grid.toRows)
def box23860_29_gram6_right : Option (Grid 12) := box23860_29_gram6_rightRows.map Grid.ofRows
theorem box23860_29_gram6_right_eq : splitChild? row23860Orientation.signs box23860_29_gram6_run0 0 0 0 5 (188899895887498) true = box23860_29_gram6_right := by decide +kernel

def box23860_29_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram6_left.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
def box23860_29_gram7_run0 : Option (Grid 12) := box23860_29_gram7_run0Rows.map Grid.ofRows
theorem box23860_29_gram7_run0_eq : (box23860_29_gram6_left.bind (run row23860Orientation.signs 1 0x4251)) = box23860_29_gram7_run0 := by decide +kernel

theorem box23860_29_gram7_run : box23860_29_gram6_left.bind (run row23860Orientation.signs 1 0x4251) = box23860_29_gram7_run0 :=
  box23860_29_gram7_run0_eq

def box23860_29_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram7_run0 0 0 1 11 (82815219077317) false).map Grid.toRows)
def box23860_29_gram7_left : Option (Grid 12) := box23860_29_gram7_leftRows.map Grid.ofRows
theorem box23860_29_gram7_left_eq : splitChild? row23860Orientation.signs box23860_29_gram7_run0 0 0 1 11 (82815219077317) false = box23860_29_gram7_left := by decide +kernel

def box23860_29_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram7_run0 0 0 1 11 (82815219077317) true).map Grid.toRows)
def box23860_29_gram7_right : Option (Grid 12) := box23860_29_gram7_rightRows.map Grid.ofRows
theorem box23860_29_gram7_right_eq : splitChild? row23860Orientation.signs box23860_29_gram7_run0 0 0 1 11 (82815219077317) true = box23860_29_gram7_right := by decide +kernel

def box23860_29_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram7_left.bind (run row23860Orientation.signs 11 0x2130605265403240431061b5a5b440514321425354b1))).map Grid.toRows)
def box23860_29_gram8_run0 : Option (Grid 12) := box23860_29_gram8_run0Rows.map Grid.ofRows
theorem box23860_29_gram8_run0_eq : (box23860_29_gram7_left.bind (run row23860Orientation.signs 11 0x2130605265403240431061b5a5b440514321425354b1)) = box23860_29_gram8_run0 := by decide +kernel

theorem box23860_29_gram8_run : box23860_29_gram7_left.bind (run row23860Orientation.signs 11 0x2130605265403240431061b5a5b440514321425354b1) = box23860_29_gram8_run0 :=
  box23860_29_gram8_run0_eq

def box23860_29_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram8_run0 0 0 0 5 (178685132959994) false).map Grid.toRows)
def box23860_29_gram8_left : Option (Grid 12) := box23860_29_gram8_leftRows.map Grid.ofRows
theorem box23860_29_gram8_left_eq : splitChild? row23860Orientation.signs box23860_29_gram8_run0 0 0 0 5 (178685132959994) false = box23860_29_gram8_left := by decide +kernel

def box23860_29_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram8_run0 0 0 0 5 (178685132959994) true).map Grid.toRows)
def box23860_29_gram8_right : Option (Grid 12) := box23860_29_gram8_rightRows.map Grid.ofRows
theorem box23860_29_gram8_right_eq : splitChild? row23860Orientation.signs box23860_29_gram8_run0 0 0 0 5 (178685132959994) true = box23860_29_gram8_right := by decide +kernel

def box23860_29_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram8_left.bind (run row23860Orientation.signs 22 0xa072705275327321712032107385a243a3727532432121303210a243a3727032425121303210738521505310))).map Grid.toRows)
def box23860_29_gram9_run0 : Option (Grid 12) := box23860_29_gram9_run0Rows.map Grid.ofRows
theorem box23860_29_gram9_run0_eq : (box23860_29_gram8_left.bind (run row23860Orientation.signs 22 0xa072705275327321712032107385a243a3727532432121303210a243a3727032425121303210738521505310)) = box23860_29_gram9_run0 := by decide +kernel

theorem box23860_29_gram9_run : box23860_29_gram8_left.bind (run row23860Orientation.signs 22 0xa072705275327321712032107385a243a3727532432121303210a243a3727032425121303210738521505310) = box23860_29_gram9_run0 :=
  box23860_29_gram9_run0_eq

def box23860_29_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram9_run0 0 0 1 11 (77466409635969) false).map Grid.toRows)
def box23860_29_gram9_left : Option (Grid 12) := box23860_29_gram9_leftRows.map Grid.ofRows
theorem box23860_29_gram9_left_eq : splitChild? row23860Orientation.signs box23860_29_gram9_run0 0 0 1 11 (77466409635969) false = box23860_29_gram9_left := by decide +kernel

def box23860_29_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram9_run0 0 0 1 11 (77466409635969) true).map Grid.toRows)
def box23860_29_gram9_right : Option (Grid 12) := box23860_29_gram9_rightRows.map Grid.ofRows
theorem box23860_29_gram9_right_eq : splitChild? row23860Orientation.signs box23860_29_gram9_run0 0 0 1 11 (77466409635969) true = box23860_29_gram9_right := by decide +kernel

def box23860_29_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051))).map Grid.toRows)
def box23860_29_gram29_run0 : Option (Grid 12) := box23860_29_gram29_run0Rows.map Grid.ofRows
theorem box23860_29_gram29_run0_eq : (box23860_29_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051)) = box23860_29_gram29_run0 := by decide +kernel

theorem box23860_29_gram29_run : box23860_29_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051) = box23860_29_gram29_run0 :=
  box23860_29_gram29_run0_eq

def box23860_29_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram29_run0 0 0 0 5 (178685132959994) false).map Grid.toRows)
def box23860_29_gram29_left : Option (Grid 12) := box23860_29_gram29_leftRows.map Grid.ofRows
theorem box23860_29_gram29_left_eq : splitChild? row23860Orientation.signs box23860_29_gram29_run0 0 0 0 5 (178685132959994) false = box23860_29_gram29_left := by decide +kernel

def box23860_29_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram29_run0 0 0 0 5 (178685132959994) true).map Grid.toRows)
def box23860_29_gram29_right : Option (Grid 12) := box23860_29_gram29_rightRows.map Grid.ofRows
theorem box23860_29_gram29_right_eq : splitChild? row23860Orientation.signs box23860_29_gram29_run0 0 0 0 5 (178685132959994) true = box23860_29_gram29_right := by decide +kernel

def box23860_29_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram29_left.bind (run row23860Orientation.signs 13 0xa3727052753221303210a5b47053213032107385703221505310))).map Grid.toRows)
def box23860_29_gram30_run0 : Option (Grid 12) := box23860_29_gram30_run0Rows.map Grid.ofRows
theorem box23860_29_gram30_run0_eq : (box23860_29_gram29_left.bind (run row23860Orientation.signs 13 0xa3727052753221303210a5b47053213032107385703221505310)) = box23860_29_gram30_run0 := by decide +kernel

theorem box23860_29_gram30_run : box23860_29_gram29_left.bind (run row23860Orientation.signs 13 0xa3727052753221303210a5b47053213032107385703221505310) = box23860_29_gram30_run0 :=
  box23860_29_gram30_run0_eq

def box23860_29_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram30_run0 0 0 1 11 (88164028518665) false).map Grid.toRows)
def box23860_29_gram30_left : Option (Grid 12) := box23860_29_gram30_leftRows.map Grid.ofRows
theorem box23860_29_gram30_left_eq : splitChild? row23860Orientation.signs box23860_29_gram30_run0 0 0 1 11 (88164028518665) false = box23860_29_gram30_left := by decide +kernel

def box23860_29_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram30_run0 0 0 1 11 (88164028518665) true).map Grid.toRows)
def box23860_29_gram30_right : Option (Grid 12) := box23860_29_gram30_rightRows.map Grid.ofRows
theorem box23860_29_gram30_right_eq : splitChild? row23860Orientation.signs box23860_29_gram30_run0 0 0 1 11 (88164028518665) true = box23860_29_gram30_right := by decide +kernel

def box23860_29_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310))).map Grid.toRows)
def box23860_29_gram41_run0 : Option (Grid 12) := box23860_29_gram41_run0Rows.map Grid.ofRows
theorem box23860_29_gram41_run0_eq : (box23860_29_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310)) = box23860_29_gram41_run0 := by decide +kernel

theorem box23860_29_gram41_run : box23860_29_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310) = box23860_29_gram41_run0 :=
  box23860_29_gram41_run0_eq

def box23860_29_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram41_run0 0 0 1 11 (88164028518665) false).map Grid.toRows)
def box23860_29_gram41_left : Option (Grid 12) := box23860_29_gram41_leftRows.map Grid.ofRows
theorem box23860_29_gram41_left_eq : splitChild? row23860Orientation.signs box23860_29_gram41_run0 0 0 1 11 (88164028518665) false = box23860_29_gram41_left := by decide +kernel

def box23860_29_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram41_run0 0 0 1 11 (88164028518665) true).map Grid.toRows)
def box23860_29_gram41_right : Option (Grid 12) := box23860_29_gram41_rightRows.map Grid.ofRows
theorem box23860_29_gram41_right_eq : splitChild? row23860Orientation.signs box23860_29_gram41_run0 0 0 1 11 (88164028518665) true = box23860_29_gram41_right := by decide +kernel

def box23860_29_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram6_right.bind (run row23860Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23860_29_gram56_run0 : Option (Grid 12) := box23860_29_gram56_run0Rows.map Grid.ofRows
theorem box23860_29_gram56_run0_eq : (box23860_29_gram6_right.bind (run row23860Orientation.signs 1 0x61b5)) = box23860_29_gram56_run0 := by decide +kernel

theorem box23860_29_gram56_run : box23860_29_gram6_right.bind (run row23860Orientation.signs 1 0x61b5) = box23860_29_gram56_run0 :=
  box23860_29_gram56_run0_eq

def box23860_29_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram56_run0 0 0 1 11 (82815219077317) false).map Grid.toRows)
def box23860_29_gram56_left : Option (Grid 12) := box23860_29_gram56_leftRows.map Grid.ofRows
theorem box23860_29_gram56_left_eq : splitChild? row23860Orientation.signs box23860_29_gram56_run0 0 0 1 11 (82815219077317) false = box23860_29_gram56_left := by decide +kernel

def box23860_29_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram56_run0 0 0 1 11 (82815219077317) true).map Grid.toRows)
def box23860_29_gram56_right : Option (Grid 12) := box23860_29_gram56_rightRows.map Grid.ofRows
theorem box23860_29_gram56_right_eq : splitChild? row23860Orientation.signs box23860_29_gram56_run0 0 0 1 11 (82815219077317) true = box23860_29_gram56_right := by decide +kernel

def box23860_29_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_29_gram57_run0 : Option (Grid 12) := box23860_29_gram57_run0Rows.map Grid.ofRows
theorem box23860_29_gram57_run0_eq : (box23860_29_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_29_gram57_run0 := by decide +kernel

theorem box23860_29_gram57_run : box23860_29_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_29_gram57_run0 :=
  box23860_29_gram57_run0_eq

def box23860_29_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram57_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram57_left : Option (Grid 12) := box23860_29_gram57_leftRows.map Grid.ofRows
theorem box23860_29_gram57_left_eq : splitChild? row23860Orientation.signs box23860_29_gram57_run0 0 0 0 5 (199114658815002) false = box23860_29_gram57_left := by decide +kernel

def box23860_29_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram57_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram57_right : Option (Grid 12) := box23860_29_gram57_rightRows.map Grid.ofRows
theorem box23860_29_gram57_right_eq : splitChild? row23860Orientation.signs box23860_29_gram57_run0 0 0 0 5 (199114658815002) true = box23860_29_gram57_right := by decide +kernel

def box23860_29_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_29_gram80_run0 : Option (Grid 12) := box23860_29_gram80_run0Rows.map Grid.ofRows
theorem box23860_29_gram80_run0_eq : (box23860_29_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_29_gram80_run0 := by decide +kernel

theorem box23860_29_gram80_run : box23860_29_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_29_gram80_run0 :=
  box23860_29_gram80_run0_eq

def box23860_29_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram80_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram80_left : Option (Grid 12) := box23860_29_gram80_leftRows.map Grid.ofRows
theorem box23860_29_gram80_left_eq : splitChild? row23860Orientation.signs box23860_29_gram80_run0 0 0 0 5 (199114658815002) false = box23860_29_gram80_left := by decide +kernel

def box23860_29_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram80_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram80_right : Option (Grid 12) := box23860_29_gram80_rightRows.map Grid.ofRows
theorem box23860_29_gram80_right_eq : splitChild? row23860Orientation.signs box23860_29_gram80_run0 0 0 0 5 (199114658815002) true = box23860_29_gram80_right := by decide +kernel

def box23860_29_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram80_left.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_29_gram81_run0 : Option (Grid 12) := box23860_29_gram81_run0Rows.map Grid.ofRows
theorem box23860_29_gram81_run0_eq : (box23860_29_gram80_left.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_29_gram81_run0 := by decide +kernel

theorem box23860_29_gram81_run : box23860_29_gram80_left.bind (run row23860Orientation.signs 2 0x95305310) = box23860_29_gram81_run0 :=
  box23860_29_gram81_run0_eq

def box23860_29_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram81_run0 0 0 1 11 (88164028518665) false).map Grid.toRows)
def box23860_29_gram81_left : Option (Grid 12) := box23860_29_gram81_leftRows.map Grid.ofRows
theorem box23860_29_gram81_left_eq : splitChild? row23860Orientation.signs box23860_29_gram81_run0 0 0 1 11 (88164028518665) false = box23860_29_gram81_left := by decide +kernel

def box23860_29_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram81_run0 0 0 1 11 (88164028518665) true).map Grid.toRows)
def box23860_29_gram81_right : Option (Grid 12) := box23860_29_gram81_rightRows.map Grid.ofRows
theorem box23860_29_gram81_right_eq : splitChild? row23860Orientation.signs box23860_29_gram81_run0 0 0 1 11 (88164028518665) true = box23860_29_gram81_right := by decide +kernel

def box23860_29_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram80_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_29_gram96_run0 : Option (Grid 12) := box23860_29_gram96_run0Rows.map Grid.ofRows
theorem box23860_29_gram96_run0_eq : (box23860_29_gram80_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_29_gram96_run0 := by decide +kernel

theorem box23860_29_gram96_run : box23860_29_gram80_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_29_gram96_run0 :=
  box23860_29_gram96_run0_eq

def box23860_29_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram96_run0 0 0 1 11 (88164028518665) false).map Grid.toRows)
def box23860_29_gram96_left : Option (Grid 12) := box23860_29_gram96_leftRows.map Grid.ofRows
theorem box23860_29_gram96_left_eq : splitChild? row23860Orientation.signs box23860_29_gram96_run0 0 0 1 11 (88164028518665) false = box23860_29_gram96_left := by decide +kernel

def box23860_29_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram96_run0 0 0 1 11 (88164028518665) true).map Grid.toRows)
def box23860_29_gram96_right : Option (Grid 12) := box23860_29_gram96_rightRows.map Grid.ofRows
theorem box23860_29_gram96_right_eq : splitChild? row23860Orientation.signs box23860_29_gram96_run0 0 0 1 11 (88164028518665) true = box23860_29_gram96_right := by decide +kernel

def box23860_29_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_29_gram111_run0 : Option (Grid 12) := box23860_29_gram111_run0Rows.map Grid.ofRows
theorem box23860_29_gram111_run0_eq : (box23860_29_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_29_gram111_run0 := by decide +kernel

theorem box23860_29_gram111_run : box23860_29_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_29_gram111_run0 :=
  box23860_29_gram111_run0_eq

def box23860_29_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram111_run0 0 0 0 5 (188899895887498) false).map Grid.toRows)
def box23860_29_gram111_left : Option (Grid 12) := box23860_29_gram111_leftRows.map Grid.ofRows
theorem box23860_29_gram111_left_eq : splitChild? row23860Orientation.signs box23860_29_gram111_run0 0 0 0 5 (188899895887498) false = box23860_29_gram111_left := by decide +kernel

def box23860_29_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram111_run0 0 0 0 5 (188899895887498) true).map Grid.toRows)
def box23860_29_gram111_right : Option (Grid 12) := box23860_29_gram111_rightRows.map Grid.ofRows
theorem box23860_29_gram111_right_eq : splitChild? row23860Orientation.signs box23860_29_gram111_run0 0 0 0 5 (188899895887498) true = box23860_29_gram111_right := by decide +kernel

def box23860_29_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051))).map Grid.toRows)
def box23860_29_gram112_run0 : Option (Grid 12) := box23860_29_gram112_run0Rows.map Grid.ofRows
theorem box23860_29_gram112_run0_eq : (box23860_29_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051)) = box23860_29_gram112_run0 := by decide +kernel

theorem box23860_29_gram112_run : box23860_29_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051) = box23860_29_gram112_run0 :=
  box23860_29_gram112_run0_eq

def box23860_29_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram112_run0 0 0 1 11 (104210456842709) false).map Grid.toRows)
def box23860_29_gram112_left : Option (Grid 12) := box23860_29_gram112_leftRows.map Grid.ofRows
theorem box23860_29_gram112_left_eq : splitChild? row23860Orientation.signs box23860_29_gram112_run0 0 0 1 11 (104210456842709) false = box23860_29_gram112_left := by decide +kernel

def box23860_29_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram112_run0 0 0 1 11 (104210456842709) true).map Grid.toRows)
def box23860_29_gram112_right : Option (Grid 12) := box23860_29_gram112_rightRows.map Grid.ofRows
theorem box23860_29_gram112_right_eq : splitChild? row23860Orientation.signs box23860_29_gram112_run0 0 0 1 11 (104210456842709) true = box23860_29_gram112_right := by decide +kernel

def box23860_29_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1))).map Grid.toRows)
def box23860_29_gram113_run0 : Option (Grid 12) := box23860_29_gram113_run0Rows.map Grid.ofRows
theorem box23860_29_gram113_run0_eq : (box23860_29_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1)) = box23860_29_gram113_run0 := by decide +kernel

theorem box23860_29_gram113_run : box23860_29_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1) = box23860_29_gram113_run0 :=
  box23860_29_gram113_run0_eq

def box23860_29_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram113_run0 0 0 0 5 (178685132959994) false).map Grid.toRows)
def box23860_29_gram113_left : Option (Grid 12) := box23860_29_gram113_leftRows.map Grid.ofRows
theorem box23860_29_gram113_left_eq : splitChild? row23860Orientation.signs box23860_29_gram113_run0 0 0 0 5 (178685132959994) false = box23860_29_gram113_left := by decide +kernel

def box23860_29_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram113_run0 0 0 0 5 (178685132959994) true).map Grid.toRows)
def box23860_29_gram113_right : Option (Grid 12) := box23860_29_gram113_rightRows.map Grid.ofRows
theorem box23860_29_gram113_right_eq : splitChild? row23860Orientation.signs box23860_29_gram113_run0 0 0 0 5 (178685132959994) true = box23860_29_gram113_right := by decide +kernel

def box23860_29_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310))).map Grid.toRows)
def box23860_29_gram121_run0 : Option (Grid 12) := box23860_29_gram121_run0Rows.map Grid.ofRows
theorem box23860_29_gram121_run0_eq : (box23860_29_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310)) = box23860_29_gram121_run0 := by decide +kernel

theorem box23860_29_gram121_run : box23860_29_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310) = box23860_29_gram121_run0 :=
  box23860_29_gram121_run0_eq

def box23860_29_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram121_run0 0 0 1 11 (98861647401361) false).map Grid.toRows)
def box23860_29_gram121_left : Option (Grid 12) := box23860_29_gram121_leftRows.map Grid.ofRows
theorem box23860_29_gram121_left_eq : splitChild? row23860Orientation.signs box23860_29_gram121_run0 0 0 1 11 (98861647401361) false = box23860_29_gram121_left := by decide +kernel

def box23860_29_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram121_run0 0 0 1 11 (98861647401361) true).map Grid.toRows)
def box23860_29_gram121_right : Option (Grid 12) := box23860_29_gram121_rightRows.map Grid.ofRows
theorem box23860_29_gram121_right_eq : splitChild? row23860Orientation.signs box23860_29_gram121_run0 0 0 1 11 (98861647401361) true = box23860_29_gram121_right := by decide +kernel

def box23860_29_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1))).map Grid.toRows)
def box23860_29_gram134_run0 : Option (Grid 12) := box23860_29_gram134_run0Rows.map Grid.ofRows
theorem box23860_29_gram134_run0_eq : (box23860_29_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1)) = box23860_29_gram134_run0 := by decide +kernel

theorem box23860_29_gram134_run : box23860_29_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1) = box23860_29_gram134_run0 :=
  box23860_29_gram134_run0_eq

def box23860_29_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram134_run0 0 0 0 5 (178685132959994) false).map Grid.toRows)
def box23860_29_gram134_left : Option (Grid 12) := box23860_29_gram134_leftRows.map Grid.ofRows
theorem box23860_29_gram134_left_eq : splitChild? row23860Orientation.signs box23860_29_gram134_run0 0 0 0 5 (178685132959994) false = box23860_29_gram134_left := by decide +kernel

def box23860_29_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram134_run0 0 0 0 5 (178685132959994) true).map Grid.toRows)
def box23860_29_gram134_right : Option (Grid 12) := box23860_29_gram134_rightRows.map Grid.ofRows
theorem box23860_29_gram134_right_eq : splitChild? row23860Orientation.signs box23860_29_gram134_run0 0 0 0 5 (178685132959994) true = box23860_29_gram134_right := by decide +kernel

theorem box23860_29_gram145_run : box23860_29_gram111_right.bind (run row23860Orientation.signs 0 0x0) = box23860_29_gram111_right :=
  run_from_zero row23860Orientation.signs 0 box23860_29_gram111_right

def box23860_29_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram111_right 0 0 1 11 (104210456842709) false).map Grid.toRows)
def box23860_29_gram145_left : Option (Grid 12) := box23860_29_gram145_leftRows.map Grid.ofRows
theorem box23860_29_gram145_left_eq : splitChild? row23860Orientation.signs box23860_29_gram111_right 0 0 1 11 (104210456842709) false = box23860_29_gram145_left := by decide +kernel

def box23860_29_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram111_right 0 0 1 11 (104210456842709) true).map Grid.toRows)
def box23860_29_gram145_right : Option (Grid 12) := box23860_29_gram145_rightRows.map Grid.ofRows
theorem box23860_29_gram145_right_eq : splitChild? row23860Orientation.signs box23860_29_gram111_right 0 0 1 11 (104210456842709) true = box23860_29_gram145_right := by decide +kernel

def box23860_29_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram145_left.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
def box23860_29_gram146_run0 : Option (Grid 12) := box23860_29_gram146_run0Rows.map Grid.ofRows
theorem box23860_29_gram146_run0_eq : (box23860_29_gram145_left.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_29_gram146_run0 := by decide +kernel

theorem box23860_29_gram146_run : box23860_29_gram145_left.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_29_gram146_run0 :=
  box23860_29_gram146_run0_eq

def box23860_29_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram146_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram146_left : Option (Grid 12) := box23860_29_gram146_leftRows.map Grid.ofRows
theorem box23860_29_gram146_left_eq : splitChild? row23860Orientation.signs box23860_29_gram146_run0 0 0 0 5 (199114658815002) false = box23860_29_gram146_left := by decide +kernel

def box23860_29_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram146_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram146_right : Option (Grid 12) := box23860_29_gram146_rightRows.map Grid.ofRows
theorem box23860_29_gram146_right_eq : splitChild? row23860Orientation.signs box23860_29_gram146_run0 0 0 0 5 (199114658815002) true = box23860_29_gram146_right := by decide +kernel

def box23860_29_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram146_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310))).map Grid.toRows)
def box23860_29_gram147_run0 : Option (Grid 12) := box23860_29_gram147_run0Rows.map Grid.ofRows
theorem box23860_29_gram147_run0_eq : (box23860_29_gram146_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310)) = box23860_29_gram147_run0 := by decide +kernel

theorem box23860_29_gram147_run : box23860_29_gram146_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310) = box23860_29_gram147_run0 :=
  box23860_29_gram147_run0_eq

def box23860_29_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram147_run0 0 0 1 11 (98861647401361) false).map Grid.toRows)
def box23860_29_gram147_left : Option (Grid 12) := box23860_29_gram147_leftRows.map Grid.ofRows
theorem box23860_29_gram147_left_eq : splitChild? row23860Orientation.signs box23860_29_gram147_run0 0 0 1 11 (98861647401361) false = box23860_29_gram147_left := by decide +kernel

def box23860_29_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram147_run0 0 0 1 11 (98861647401361) true).map Grid.toRows)
def box23860_29_gram147_right : Option (Grid 12) := box23860_29_gram147_rightRows.map Grid.ofRows
theorem box23860_29_gram147_right_eq : splitChild? row23860Orientation.signs box23860_29_gram147_run0 0 0 1 11 (98861647401361) true = box23860_29_gram147_right := by decide +kernel

def box23860_29_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram146_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_29_gram162_run0 : Option (Grid 12) := box23860_29_gram162_run0Rows.map Grid.ofRows
theorem box23860_29_gram162_run0_eq : (box23860_29_gram146_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_29_gram162_run0 := by decide +kernel

theorem box23860_29_gram162_run : box23860_29_gram146_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_29_gram162_run0 :=
  box23860_29_gram162_run0_eq

def box23860_29_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram162_run0 0 0 1 11 (98861647401361) false).map Grid.toRows)
def box23860_29_gram162_left : Option (Grid 12) := box23860_29_gram162_leftRows.map Grid.ofRows
theorem box23860_29_gram162_left_eq : splitChild? row23860Orientation.signs box23860_29_gram162_run0 0 0 1 11 (98861647401361) false = box23860_29_gram162_left := by decide +kernel

def box23860_29_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram162_run0 0 0 1 11 (98861647401361) true).map Grid.toRows)
def box23860_29_gram162_right : Option (Grid 12) := box23860_29_gram162_rightRows.map Grid.ofRows
theorem box23860_29_gram162_right_eq : splitChild? row23860Orientation.signs box23860_29_gram162_run0 0 0 1 11 (98861647401361) true = box23860_29_gram162_right := by decide +kernel

def box23860_29_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram145_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_29_gram177_run0 : Option (Grid 12) := box23860_29_gram177_run0Rows.map Grid.ofRows
theorem box23860_29_gram177_run0_eq : (box23860_29_gram145_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_29_gram177_run0 := by decide +kernel

theorem box23860_29_gram177_run : box23860_29_gram145_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_29_gram177_run0 :=
  box23860_29_gram177_run0_eq

def box23860_29_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram177_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram177_left : Option (Grid 12) := box23860_29_gram177_leftRows.map Grid.ofRows
theorem box23860_29_gram177_left_eq : splitChild? row23860Orientation.signs box23860_29_gram177_run0 0 0 0 5 (199114658815002) false = box23860_29_gram177_left := by decide +kernel

def box23860_29_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram177_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram177_right : Option (Grid 12) := box23860_29_gram177_rightRows.map Grid.ofRows
theorem box23860_29_gram177_right_eq : splitChild? row23860Orientation.signs box23860_29_gram177_run0 0 0 0 5 (199114658815002) true = box23860_29_gram177_right := by decide +kernel

def box23860_29_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram177_left.bind (run row23860Orientation.signs 20 0xa372a243a372a243a3727385a243a372753273854253a243a3727532321073854253435121505310))).map Grid.toRows)
def box23860_29_gram178_run0 : Option (Grid 12) := box23860_29_gram178_run0Rows.map Grid.ofRows
theorem box23860_29_gram178_run0_eq : (box23860_29_gram177_left.bind (run row23860Orientation.signs 20 0xa372a243a372a243a3727385a243a372753273854253a243a3727532321073854253435121505310)) = box23860_29_gram178_run0 := by decide +kernel

theorem box23860_29_gram178_run : box23860_29_gram177_left.bind (run row23860Orientation.signs 20 0xa372a243a372a243a3727385a243a372753273854253a243a3727532321073854253435121505310) = box23860_29_gram178_run0 :=
  box23860_29_gram178_run0_eq

def box23860_29_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram178_run0 0 0 1 11 (109559266284057) false).map Grid.toRows)
def box23860_29_gram178_left : Option (Grid 12) := box23860_29_gram178_leftRows.map Grid.ofRows
theorem box23860_29_gram178_left_eq : splitChild? row23860Orientation.signs box23860_29_gram178_run0 0 0 1 11 (109559266284057) false = box23860_29_gram178_left := by decide +kernel

def box23860_29_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram178_run0 0 0 1 11 (109559266284057) true).map Grid.toRows)
def box23860_29_gram178_right : Option (Grid 12) := box23860_29_gram178_rightRows.map Grid.ofRows
theorem box23860_29_gram178_right_eq : splitChild? row23860Orientation.signs box23860_29_gram178_run0 0 0 1 11 (109559266284057) true = box23860_29_gram178_right := by decide +kernel

def box23860_29_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram177_right.bind (run row23860Orientation.signs 3 0x845343515310))).map Grid.toRows)
def box23860_29_gram187_run0 : Option (Grid 12) := box23860_29_gram187_run0Rows.map Grid.ofRows
theorem box23860_29_gram187_run0_eq : (box23860_29_gram177_right.bind (run row23860Orientation.signs 3 0x845343515310)) = box23860_29_gram187_run0 := by decide +kernel

theorem box23860_29_gram187_run : box23860_29_gram177_right.bind (run row23860Orientation.signs 3 0x845343515310) = box23860_29_gram187_run0 :=
  box23860_29_gram187_run0_eq

def box23860_29_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram187_run0 0 0 1 11 (109559266284057) false).map Grid.toRows)
def box23860_29_gram187_left : Option (Grid 12) := box23860_29_gram187_leftRows.map Grid.ofRows
theorem box23860_29_gram187_left_eq : splitChild? row23860Orientation.signs box23860_29_gram187_run0 0 0 1 11 (109559266284057) false = box23860_29_gram187_left := by decide +kernel

def box23860_29_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram187_run0 0 0 1 11 (109559266284057) true).map Grid.toRows)
def box23860_29_gram187_right : Option (Grid 12) := box23860_29_gram187_rightRows.map Grid.ofRows
theorem box23860_29_gram187_right_eq : splitChild? row23860Orientation.signs box23860_29_gram187_run0 0 0 1 11 (109559266284057) true = box23860_29_gram187_right := by decide +kernel

def box23860_29_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram187_left.bind (run row23860Orientation.signs 14 0xa37270323240425395434051954194b091b0b96061b5738554b1b051))).map Grid.toRows)
def box23860_29_gram188_run0 : Option (Grid 12) := box23860_29_gram188_run0Rows.map Grid.ofRows
theorem box23860_29_gram188_run0_eq : (box23860_29_gram187_left.bind (run row23860Orientation.signs 14 0xa37270323240425395434051954194b091b0b96061b5738554b1b051)) = box23860_29_gram188_run0 := by decide +kernel

theorem box23860_29_gram188_run : box23860_29_gram187_left.bind (run row23860Orientation.signs 14 0xa37270323240425395434051954194b091b0b96061b5738554b1b051) = box23860_29_gram188_run0 :=
  box23860_29_gram188_run0_eq

def box23860_29_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram188_run0 0 0 0 5 (204222040278754) false).map Grid.toRows)
def box23860_29_gram188_left : Option (Grid 12) := box23860_29_gram188_leftRows.map Grid.ofRows
theorem box23860_29_gram188_left_eq : splitChild? row23860Orientation.signs box23860_29_gram188_run0 0 0 0 5 (204222040278754) false = box23860_29_gram188_left := by decide +kernel

def box23860_29_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram188_run0 0 0 0 5 (204222040278754) true).map Grid.toRows)
def box23860_29_gram188_right : Option (Grid 12) := box23860_29_gram188_rightRows.map Grid.ofRows
theorem box23860_29_gram188_right_eq : splitChild? row23860Orientation.signs box23860_29_gram188_run0 0 0 0 5 (204222040278754) true = box23860_29_gram188_right := by decide +kernel

def box23860_29_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_29_gram202_run0 : Option (Grid 12) := box23860_29_gram202_run0Rows.map Grid.ofRows
theorem box23860_29_gram202_run0_eq : (box23860_29_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_29_gram202_run0 := by decide +kernel

theorem box23860_29_gram202_run : box23860_29_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_29_gram202_run0 :=
  box23860_29_gram202_run0_eq

def box23860_29_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram202_run0 0 0 1 11 (157698551256187) false).map Grid.toRows)
def box23860_29_gram202_left : Option (Grid 12) := box23860_29_gram202_leftRows.map Grid.ofRows
theorem box23860_29_gram202_left_eq : splitChild? row23860Orientation.signs box23860_29_gram202_run0 0 0 1 11 (157698551256187) false = box23860_29_gram202_left := by decide +kernel

def box23860_29_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram202_run0 0 0 1 11 (157698551256187) true).map Grid.toRows)
def box23860_29_gram202_right : Option (Grid 12) := box23860_29_gram202_rightRows.map Grid.ofRows
theorem box23860_29_gram202_right_eq : splitChild? row23860Orientation.signs box23860_29_gram202_run0 0 0 1 11 (157698551256187) true = box23860_29_gram202_right := by decide +kernel

theorem box23860_29_gram203_run : box23860_29_gram202_left.bind (run row23860Orientation.signs 0 0x0) = box23860_29_gram202_left :=
  run_from_zero row23860Orientation.signs 0 box23860_29_gram202_left

def box23860_29_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram202_left 0 0 0 5 (168470370032490) false).map Grid.toRows)
def box23860_29_gram203_left : Option (Grid 12) := box23860_29_gram203_leftRows.map Grid.ofRows
theorem box23860_29_gram203_left_eq : splitChild? row23860Orientation.signs box23860_29_gram202_left 0 0 0 5 (168470370032490) false = box23860_29_gram203_left := by decide +kernel

def box23860_29_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram202_left 0 0 0 5 (168470370032490) true).map Grid.toRows)
def box23860_29_gram203_right : Option (Grid 12) := box23860_29_gram203_rightRows.map Grid.ofRows
theorem box23860_29_gram203_right_eq : splitChild? row23860Orientation.signs box23860_29_gram202_left 0 0 0 5 (168470370032490) true = box23860_29_gram203_right := by decide +kernel

def box23860_29_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram203_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
def box23860_29_gram205_run0 : Option (Grid 12) := box23860_29_gram205_run0Rows.map Grid.ofRows
theorem box23860_29_gram205_run0_eq : (box23860_29_gram203_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_29_gram205_run0 := by decide +kernel

theorem box23860_29_gram205_run : box23860_29_gram203_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_29_gram205_run0 :=
  box23860_29_gram205_run0_eq

def box23860_29_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram205_run0 0 0 1 11 (136303313490796) false).map Grid.toRows)
def box23860_29_gram205_left : Option (Grid 12) := box23860_29_gram205_leftRows.map Grid.ofRows
theorem box23860_29_gram205_left_eq : splitChild? row23860Orientation.signs box23860_29_gram205_run0 0 0 1 11 (136303313490796) false = box23860_29_gram205_left := by decide +kernel

def box23860_29_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram205_run0 0 0 1 11 (136303313490796) true).map Grid.toRows)
def box23860_29_gram205_right : Option (Grid 12) := box23860_29_gram205_rightRows.map Grid.ofRows
theorem box23860_29_gram205_right_eq : splitChild? row23860Orientation.signs box23860_29_gram205_run0 0 0 1 11 (136303313490796) true = box23860_29_gram205_right := by decide +kernel

def box23860_29_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram205_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_29_gram206_run0 : Option (Grid 12) := box23860_29_gram206_run0Rows.map Grid.ofRows
theorem box23860_29_gram206_run0_eq : (box23860_29_gram205_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_29_gram206_run0 := by decide +kernel

theorem box23860_29_gram206_run : box23860_29_gram205_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_29_gram206_run0 :=
  box23860_29_gram206_run0_eq

def box23860_29_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram206_run0 0 0 0 5 (188899895887498) false).map Grid.toRows)
def box23860_29_gram206_left : Option (Grid 12) := box23860_29_gram206_leftRows.map Grid.ofRows
theorem box23860_29_gram206_left_eq : splitChild? row23860Orientation.signs box23860_29_gram206_run0 0 0 0 5 (188899895887498) false = box23860_29_gram206_left := by decide +kernel

def box23860_29_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram206_run0 0 0 0 5 (188899895887498) true).map Grid.toRows)
def box23860_29_gram206_right : Option (Grid 12) := box23860_29_gram206_rightRows.map Grid.ofRows
theorem box23860_29_gram206_right_eq : splitChild? row23860Orientation.signs box23860_29_gram206_run0 0 0 0 5 (188899895887498) true = box23860_29_gram206_right := by decide +kernel

def box23860_29_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram206_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23860_29_gram214_run0 : Option (Grid 12) := box23860_29_gram214_run0Rows.map Grid.ofRows
theorem box23860_29_gram214_run0_eq : (box23860_29_gram206_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_29_gram214_run0 := by decide +kernel

theorem box23860_29_gram214_run : box23860_29_gram206_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_29_gram214_run0 :=
  box23860_29_gram214_run0_eq

def box23860_29_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram214_run0 0 0 1 11 (125605694608100) false).map Grid.toRows)
def box23860_29_gram214_left : Option (Grid 12) := box23860_29_gram214_leftRows.map Grid.ofRows
theorem box23860_29_gram214_left_eq : splitChild? row23860Orientation.signs box23860_29_gram214_run0 0 0 1 11 (125605694608100) false = box23860_29_gram214_left := by decide +kernel

def box23860_29_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram214_run0 0 0 1 11 (125605694608100) true).map Grid.toRows)
def box23860_29_gram214_right : Option (Grid 12) := box23860_29_gram214_rightRows.map Grid.ofRows
theorem box23860_29_gram214_right_eq : splitChild? row23860Orientation.signs box23860_29_gram214_run0 0 0 1 11 (125605694608100) true = box23860_29_gram214_right := by decide +kernel

def box23860_29_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram214_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_29_gram215_run0 : Option (Grid 12) := box23860_29_gram215_run0Rows.map Grid.ofRows
theorem box23860_29_gram215_run0_eq : (box23860_29_gram214_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_29_gram215_run0 := by decide +kernel

theorem box23860_29_gram215_run : box23860_29_gram214_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_29_gram215_run0 :=
  box23860_29_gram215_run0_eq

def box23860_29_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram215_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram215_left : Option (Grid 12) := box23860_29_gram215_leftRows.map Grid.ofRows
theorem box23860_29_gram215_left_eq : splitChild? row23860Orientation.signs box23860_29_gram215_run0 0 0 0 5 (199114658815002) false = box23860_29_gram215_left := by decide +kernel

def box23860_29_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram215_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram215_right : Option (Grid 12) := box23860_29_gram215_rightRows.map Grid.ofRows
theorem box23860_29_gram215_right_eq : splitChild? row23860Orientation.signs box23860_29_gram215_run0 0 0 0 5 (199114658815002) true = box23860_29_gram215_right := by decide +kernel

def box23860_29_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram214_right.bind (run row23860Orientation.signs 2 0x61b554b1))).map Grid.toRows)
def box23860_29_gram230_run0 : Option (Grid 12) := box23860_29_gram230_run0Rows.map Grid.ofRows
theorem box23860_29_gram230_run0_eq : (box23860_29_gram214_right.bind (run row23860Orientation.signs 2 0x61b554b1)) = box23860_29_gram230_run0 := by decide +kernel

theorem box23860_29_gram230_run : box23860_29_gram214_right.bind (run row23860Orientation.signs 2 0x61b554b1) = box23860_29_gram230_run0 :=
  box23860_29_gram230_run0_eq

def box23860_29_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram230_run0 0 0 0 5 (199114658815002) false).map Grid.toRows)
def box23860_29_gram230_left : Option (Grid 12) := box23860_29_gram230_leftRows.map Grid.ofRows
theorem box23860_29_gram230_left_eq : splitChild? row23860Orientation.signs box23860_29_gram230_run0 0 0 0 5 (199114658815002) false = box23860_29_gram230_left := by decide +kernel

def box23860_29_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram230_run0 0 0 0 5 (199114658815002) true).map Grid.toRows)
def box23860_29_gram230_right : Option (Grid 12) := box23860_29_gram230_rightRows.map Grid.ofRows
theorem box23860_29_gram230_right_eq : splitChild? row23860Orientation.signs box23860_29_gram230_run0 0 0 0 5 (199114658815002) true = box23860_29_gram230_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
