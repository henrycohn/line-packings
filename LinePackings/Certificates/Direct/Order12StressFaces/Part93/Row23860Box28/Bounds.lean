module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_28_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208959985835573, 209144703789039)))).map Grid.toRows)
def box23860_28_start : Option (Grid 12) := box23860_28_startRows.map Grid.ofRows
theorem box23860_28_start_eq : (some (angleStart row23860Pattern row23860Cuts (208959985835573, 209144703789039))) = box23860_28_start := by decide +kernel

def box23860_28_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_start.bind (run row23860Orientation.signs 6 0x215321303210215321303210))).map Grid.toRows)
def box23860_28_gram0_run0 : Option (Grid 12) := box23860_28_gram0_run0Rows.map Grid.ofRows
theorem box23860_28_gram0_run0_eq : (box23860_28_start.bind (run row23860Orientation.signs 6 0x215321303210215321303210)) = box23860_28_gram0_run0 := by decide +kernel

theorem box23860_28_gram0_run : box23860_28_start.bind (run row23860Orientation.signs 6 0x215321303210215321303210) = box23860_28_gram0_run0 :=
  box23860_28_gram0_run0_eq

def box23860_28_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram0_run0 0 0 1 11 (114876007730220) false).map Grid.toRows)
def box23860_28_gram0_left : Option (Grid 12) := box23860_28_gram0_leftRows.map Grid.ofRows
theorem box23860_28_gram0_left_eq : splitChild? row23860Orientation.signs box23860_28_gram0_run0 0 0 1 11 (114876007730220) false = box23860_28_gram0_left := by decide +kernel

def box23860_28_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram0_run0 0 0 1 11 (114876007730220) true).map Grid.toRows)
def box23860_28_gram0_right : Option (Grid 12) := box23860_28_gram0_rightRows.map Grid.ofRows
theorem box23860_28_gram0_right_eq : splitChild? row23860Orientation.signs box23860_28_gram0_run0 0 0 1 11 (114876007730220) true = box23860_28_gram0_right := by decide +kernel

def box23860_28_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23860_28_gram1_run0 : Option (Grid 12) := box23860_28_gram1_run0Rows.map Grid.ofRows
theorem box23860_28_gram1_run0_eq : (box23860_28_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210)) = box23860_28_gram1_run0 := by decide +kernel

theorem box23860_28_gram1_run : box23860_28_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210) = box23860_28_gram1_run0 :=
  box23860_28_gram1_run0_eq

def box23860_28_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram1_run0 0 0 1 11 (71827184994465) false).map Grid.toRows)
def box23860_28_gram1_left : Option (Grid 12) := box23860_28_gram1_leftRows.map Grid.ofRows
theorem box23860_28_gram1_left_eq : splitChild? row23860Orientation.signs box23860_28_gram1_run0 0 0 1 11 (71827184994465) false = box23860_28_gram1_left := by decide +kernel

def box23860_28_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram1_run0 0 0 1 11 (71827184994465) true).map Grid.toRows)
def box23860_28_gram1_right : Option (Grid 12) := box23860_28_gram1_rightRows.map Grid.ofRows
theorem box23860_28_gram1_right_eq : splitChild? row23860Orientation.signs box23860_28_gram1_run0 0 0 1 11 (71827184994465) true = box23860_28_gram1_right := by decide +kernel

theorem box23860_28_gram3_run : box23860_28_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_28_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_28_gram1_right

def box23860_28_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram1_right 0 0 0 5 (168274793332565) false).map Grid.toRows)
def box23860_28_gram3_left : Option (Grid 12) := box23860_28_gram3_leftRows.map Grid.ofRows
theorem box23860_28_gram3_left_eq : splitChild? row23860Orientation.signs box23860_28_gram1_right 0 0 0 5 (168274793332565) false = box23860_28_gram3_left := by decide +kernel

def box23860_28_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram1_right 0 0 0 5 (168274793332565) true).map Grid.toRows)
def box23860_28_gram3_right : Option (Grid 12) := box23860_28_gram3_rightRows.map Grid.ofRows
theorem box23860_28_gram3_right_eq : splitChild? row23860Orientation.signs box23860_28_gram1_right 0 0 0 5 (168274793332565) true = box23860_28_gram3_right := by decide +kernel

theorem box23860_28_gram5_run : box23860_28_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_28_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_28_gram3_right

def box23860_28_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram3_right 0 0 1 11 (93351596362342) false).map Grid.toRows)
def box23860_28_gram5_left : Option (Grid 12) := box23860_28_gram5_leftRows.map Grid.ofRows
theorem box23860_28_gram5_left_eq : splitChild? row23860Orientation.signs box23860_28_gram3_right 0 0 1 11 (93351596362342) false = box23860_28_gram5_left := by decide +kernel

def box23860_28_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram3_right 0 0 1 11 (93351596362342) true).map Grid.toRows)
def box23860_28_gram5_right : Option (Grid 12) := box23860_28_gram5_rightRows.map Grid.ofRows
theorem box23860_28_gram5_right_eq : splitChild? row23860Orientation.signs box23860_28_gram3_right 0 0 1 11 (93351596362342) true = box23860_28_gram5_right := by decide +kernel

def box23860_28_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_28_gram6_run0 : Option (Grid 12) := box23860_28_gram6_run0Rows.map Grid.ofRows
theorem box23860_28_gram6_run0_eq : (box23860_28_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_28_gram6_run0 := by decide +kernel

theorem box23860_28_gram6_run : box23860_28_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_28_gram6_run0 :=
  box23860_28_gram6_run0_eq

def box23860_28_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram6_run0 0 0 0 5 (188709748560802) false).map Grid.toRows)
def box23860_28_gram6_left : Option (Grid 12) := box23860_28_gram6_leftRows.map Grid.ofRows
theorem box23860_28_gram6_left_eq : splitChild? row23860Orientation.signs box23860_28_gram6_run0 0 0 0 5 (188709748560802) false = box23860_28_gram6_left := by decide +kernel

def box23860_28_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram6_run0 0 0 0 5 (188709748560802) true).map Grid.toRows)
def box23860_28_gram6_right : Option (Grid 12) := box23860_28_gram6_rightRows.map Grid.ofRows
theorem box23860_28_gram6_right_eq : splitChild? row23860Orientation.signs box23860_28_gram6_run0 0 0 0 5 (188709748560802) true = box23860_28_gram6_right := by decide +kernel

def box23860_28_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram6_left.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
def box23860_28_gram7_run0 : Option (Grid 12) := box23860_28_gram7_run0Rows.map Grid.ofRows
theorem box23860_28_gram7_run0_eq : (box23860_28_gram6_left.bind (run row23860Orientation.signs 1 0x4251)) = box23860_28_gram7_run0 := by decide +kernel

theorem box23860_28_gram7_run : box23860_28_gram6_left.bind (run row23860Orientation.signs 1 0x4251) = box23860_28_gram7_run0 :=
  box23860_28_gram7_run0_eq

def box23860_28_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram7_run0 0 0 1 11 (82589390678403) false).map Grid.toRows)
def box23860_28_gram7_left : Option (Grid 12) := box23860_28_gram7_leftRows.map Grid.ofRows
theorem box23860_28_gram7_left_eq : splitChild? row23860Orientation.signs box23860_28_gram7_run0 0 0 1 11 (82589390678403) false = box23860_28_gram7_left := by decide +kernel

def box23860_28_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram7_run0 0 0 1 11 (82589390678403) true).map Grid.toRows)
def box23860_28_gram7_right : Option (Grid 12) := box23860_28_gram7_rightRows.map Grid.ofRows
theorem box23860_28_gram7_right_eq : splitChild? row23860Orientation.signs box23860_28_gram7_run0 0 0 1 11 (82589390678403) true = box23860_28_gram7_right := by decide +kernel

def box23860_28_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram7_left.bind (run row23860Orientation.signs 12 0xa5b42130605265403240431061b5425340514321425354b1))).map Grid.toRows)
def box23860_28_gram8_run0 : Option (Grid 12) := box23860_28_gram8_run0Rows.map Grid.ofRows
theorem box23860_28_gram8_run0_eq : (box23860_28_gram7_left.bind (run row23860Orientation.signs 12 0xa5b42130605265403240431061b5425340514321425354b1)) = box23860_28_gram8_run0 := by decide +kernel

theorem box23860_28_gram8_run : box23860_28_gram7_left.bind (run row23860Orientation.signs 12 0xa5b42130605265403240431061b5425340514321425354b1) = box23860_28_gram8_run0 :=
  box23860_28_gram8_run0_eq

def box23860_28_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram8_run0 0 0 0 5 (178492270946683) false).map Grid.toRows)
def box23860_28_gram8_left : Option (Grid 12) := box23860_28_gram8_leftRows.map Grid.ofRows
theorem box23860_28_gram8_left_eq : splitChild? row23860Orientation.signs box23860_28_gram8_run0 0 0 0 5 (178492270946683) false = box23860_28_gram8_left := by decide +kernel

def box23860_28_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram8_run0 0 0 0 5 (178492270946683) true).map Grid.toRows)
def box23860_28_gram8_right : Option (Grid 12) := box23860_28_gram8_rightRows.map Grid.ofRows
theorem box23860_28_gram8_right_eq : splitChild? row23860Orientation.signs box23860_28_gram8_run0 0 0 0 5 (178492270946683) true = box23860_28_gram8_right := by decide +kernel

def box23860_28_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram8_left.bind (run row23860Orientation.signs 16 0xa372432121303210ba644253703264b02130431032107385b051405121505310))).map Grid.toRows)
def box23860_28_gram9_run0 : Option (Grid 12) := box23860_28_gram9_run0Rows.map Grid.ofRows
theorem box23860_28_gram9_run0_eq : (box23860_28_gram8_left.bind (run row23860Orientation.signs 16 0xa372432121303210ba644253703264b02130431032107385b051405121505310)) = box23860_28_gram9_run0 := by decide +kernel

theorem box23860_28_gram9_run : box23860_28_gram8_left.bind (run row23860Orientation.signs 16 0xa372432121303210ba644253703264b02130431032107385b051405121505310) = box23860_28_gram9_run0 :=
  box23860_28_gram9_run0_eq

def box23860_28_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram9_run0 0 0 1 11 (77208287836434) false).map Grid.toRows)
def box23860_28_gram9_left : Option (Grid 12) := box23860_28_gram9_leftRows.map Grid.ofRows
theorem box23860_28_gram9_left_eq : splitChild? row23860Orientation.signs box23860_28_gram9_run0 0 0 1 11 (77208287836434) false = box23860_28_gram9_left := by decide +kernel

def box23860_28_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram9_run0 0 0 1 11 (77208287836434) true).map Grid.toRows)
def box23860_28_gram9_right : Option (Grid 12) := box23860_28_gram9_rightRows.map Grid.ofRows
theorem box23860_28_gram9_right_eq : splitChild? row23860Orientation.signs box23860_28_gram9_run0 0 0 1 11 (77208287836434) true = box23860_28_gram9_right := by decide +kernel

def box23860_28_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051))).map Grid.toRows)
def box23860_28_gram29_run0 : Option (Grid 12) := box23860_28_gram29_run0Rows.map Grid.ofRows
theorem box23860_28_gram29_run0_eq : (box23860_28_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051)) = box23860_28_gram29_run0 := by decide +kernel

theorem box23860_28_gram29_run : box23860_28_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051) = box23860_28_gram29_run0 :=
  box23860_28_gram29_run0_eq

def box23860_28_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram29_run0 0 0 0 5 (178492270946683) false).map Grid.toRows)
def box23860_28_gram29_left : Option (Grid 12) := box23860_28_gram29_leftRows.map Grid.ofRows
theorem box23860_28_gram29_left_eq : splitChild? row23860Orientation.signs box23860_28_gram29_run0 0 0 0 5 (178492270946683) false = box23860_28_gram29_left := by decide +kernel

def box23860_28_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram29_run0 0 0 0 5 (178492270946683) true).map Grid.toRows)
def box23860_28_gram29_right : Option (Grid 12) := box23860_28_gram29_rightRows.map Grid.ofRows
theorem box23860_28_gram29_right_eq : splitChild? row23860Orientation.signs box23860_28_gram29_run0 0 0 0 5 (178492270946683) true = box23860_28_gram29_right := by decide +kernel

def box23860_28_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram29_left.bind (run row23860Orientation.signs 21 0x71203210705275327132213032102130321021303210a5b470532130b720321073857032405121505310))).map Grid.toRows)
def box23860_28_gram30_run0 : Option (Grid 12) := box23860_28_gram30_run0Rows.map Grid.ofRows
theorem box23860_28_gram30_run0_eq : (box23860_28_gram29_left.bind (run row23860Orientation.signs 21 0x71203210705275327132213032102130321021303210a5b470532130b720321073857032405121505310)) = box23860_28_gram30_run0 := by decide +kernel

theorem box23860_28_gram30_run : box23860_28_gram29_left.bind (run row23860Orientation.signs 21 0x71203210705275327132213032102130321021303210a5b470532130b720321073857032405121505310) = box23860_28_gram30_run0 :=
  box23860_28_gram30_run0_eq

def box23860_28_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram30_run0 0 0 1 11 (87970493520372) false).map Grid.toRows)
def box23860_28_gram30_left : Option (Grid 12) := box23860_28_gram30_leftRows.map Grid.ofRows
theorem box23860_28_gram30_left_eq : splitChild? row23860Orientation.signs box23860_28_gram30_run0 0 0 1 11 (87970493520372) false = box23860_28_gram30_left := by decide +kernel

def box23860_28_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram30_run0 0 0 1 11 (87970493520372) true).map Grid.toRows)
def box23860_28_gram30_right : Option (Grid 12) := box23860_28_gram30_rightRows.map Grid.ofRows
theorem box23860_28_gram30_right_eq : splitChild? row23860Orientation.signs box23860_28_gram30_run0 0 0 1 11 (87970493520372) true = box23860_28_gram30_right := by decide +kernel

def box23860_28_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310))).map Grid.toRows)
def box23860_28_gram41_run0 : Option (Grid 12) := box23860_28_gram41_run0Rows.map Grid.ofRows
theorem box23860_28_gram41_run0_eq : (box23860_28_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310)) = box23860_28_gram41_run0 := by decide +kernel

theorem box23860_28_gram41_run : box23860_28_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310) = box23860_28_gram41_run0 :=
  box23860_28_gram41_run0_eq

def box23860_28_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram41_run0 0 0 1 11 (87970493520372) false).map Grid.toRows)
def box23860_28_gram41_left : Option (Grid 12) := box23860_28_gram41_leftRows.map Grid.ofRows
theorem box23860_28_gram41_left_eq : splitChild? row23860Orientation.signs box23860_28_gram41_run0 0 0 1 11 (87970493520372) false = box23860_28_gram41_left := by decide +kernel

def box23860_28_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram41_run0 0 0 1 11 (87970493520372) true).map Grid.toRows)
def box23860_28_gram41_right : Option (Grid 12) := box23860_28_gram41_rightRows.map Grid.ofRows
theorem box23860_28_gram41_right_eq : splitChild? row23860Orientation.signs box23860_28_gram41_run0 0 0 1 11 (87970493520372) true = box23860_28_gram41_right := by decide +kernel

def box23860_28_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram6_right.bind (run row23860Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23860_28_gram56_run0 : Option (Grid 12) := box23860_28_gram56_run0Rows.map Grid.ofRows
theorem box23860_28_gram56_run0_eq : (box23860_28_gram6_right.bind (run row23860Orientation.signs 1 0x61b5)) = box23860_28_gram56_run0 := by decide +kernel

theorem box23860_28_gram56_run : box23860_28_gram6_right.bind (run row23860Orientation.signs 1 0x61b5) = box23860_28_gram56_run0 :=
  box23860_28_gram56_run0_eq

def box23860_28_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram56_run0 0 0 1 11 (82589390678403) false).map Grid.toRows)
def box23860_28_gram56_left : Option (Grid 12) := box23860_28_gram56_leftRows.map Grid.ofRows
theorem box23860_28_gram56_left_eq : splitChild? row23860Orientation.signs box23860_28_gram56_run0 0 0 1 11 (82589390678403) false = box23860_28_gram56_left := by decide +kernel

def box23860_28_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram56_run0 0 0 1 11 (82589390678403) true).map Grid.toRows)
def box23860_28_gram56_right : Option (Grid 12) := box23860_28_gram56_rightRows.map Grid.ofRows
theorem box23860_28_gram56_right_eq : splitChild? row23860Orientation.signs box23860_28_gram56_run0 0 0 1 11 (82589390678403) true = box23860_28_gram56_right := by decide +kernel

def box23860_28_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_28_gram57_run0 : Option (Grid 12) := box23860_28_gram57_run0Rows.map Grid.ofRows
theorem box23860_28_gram57_run0_eq : (box23860_28_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_28_gram57_run0 := by decide +kernel

theorem box23860_28_gram57_run : box23860_28_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_28_gram57_run0 :=
  box23860_28_gram57_run0_eq

def box23860_28_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram57_run0 0 0 0 5 (198927226174920) false).map Grid.toRows)
def box23860_28_gram57_left : Option (Grid 12) := box23860_28_gram57_leftRows.map Grid.ofRows
theorem box23860_28_gram57_left_eq : splitChild? row23860Orientation.signs box23860_28_gram57_run0 0 0 0 5 (198927226174920) false = box23860_28_gram57_left := by decide +kernel

def box23860_28_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram57_run0 0 0 0 5 (198927226174920) true).map Grid.toRows)
def box23860_28_gram57_right : Option (Grid 12) := box23860_28_gram57_rightRows.map Grid.ofRows
theorem box23860_28_gram57_right_eq : splitChild? row23860Orientation.signs box23860_28_gram57_run0 0 0 0 5 (198927226174920) true = box23860_28_gram57_right := by decide +kernel

def box23860_28_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram57_right.bind (run row23860Orientation.signs 3 0x435195305310))).map Grid.toRows)
def box23860_28_gram69_run0 : Option (Grid 12) := box23860_28_gram69_run0Rows.map Grid.ofRows
theorem box23860_28_gram69_run0_eq : (box23860_28_gram57_right.bind (run row23860Orientation.signs 3 0x435195305310)) = box23860_28_gram69_run0 := by decide +kernel

theorem box23860_28_gram69_run : box23860_28_gram57_right.bind (run row23860Orientation.signs 3 0x435195305310) = box23860_28_gram69_run0 :=
  box23860_28_gram69_run0_eq

def box23860_28_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram69_run0 0 0 1 11 (77208287836434) false).map Grid.toRows)
def box23860_28_gram69_left : Option (Grid 12) := box23860_28_gram69_leftRows.map Grid.ofRows
theorem box23860_28_gram69_left_eq : splitChild? row23860Orientation.signs box23860_28_gram69_run0 0 0 1 11 (77208287836434) false = box23860_28_gram69_left := by decide +kernel

def box23860_28_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram69_run0 0 0 1 11 (77208287836434) true).map Grid.toRows)
def box23860_28_gram69_right : Option (Grid 12) := box23860_28_gram69_rightRows.map Grid.ofRows
theorem box23860_28_gram69_right_eq : splitChild? row23860Orientation.signs box23860_28_gram69_run0 0 0 1 11 (77208287836434) true = box23860_28_gram69_right := by decide +kernel

def box23860_28_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_28_gram80_run0 : Option (Grid 12) := box23860_28_gram80_run0Rows.map Grid.ofRows
theorem box23860_28_gram80_run0_eq : (box23860_28_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_28_gram80_run0 := by decide +kernel

theorem box23860_28_gram80_run : box23860_28_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_28_gram80_run0 :=
  box23860_28_gram80_run0_eq

def box23860_28_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram80_run0 0 0 0 5 (198927226174920) false).map Grid.toRows)
def box23860_28_gram80_left : Option (Grid 12) := box23860_28_gram80_leftRows.map Grid.ofRows
theorem box23860_28_gram80_left_eq : splitChild? row23860Orientation.signs box23860_28_gram80_run0 0 0 0 5 (198927226174920) false = box23860_28_gram80_left := by decide +kernel

def box23860_28_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram80_run0 0 0 0 5 (198927226174920) true).map Grid.toRows)
def box23860_28_gram80_right : Option (Grid 12) := box23860_28_gram80_rightRows.map Grid.ofRows
theorem box23860_28_gram80_right_eq : splitChild? row23860Orientation.signs box23860_28_gram80_run0 0 0 0 5 (198927226174920) true = box23860_28_gram80_right := by decide +kernel

def box23860_28_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram80_left.bind (run row23860Orientation.signs 4 0x65b0b05195305310))).map Grid.toRows)
def box23860_28_gram81_run0 : Option (Grid 12) := box23860_28_gram81_run0Rows.map Grid.ofRows
theorem box23860_28_gram81_run0_eq : (box23860_28_gram80_left.bind (run row23860Orientation.signs 4 0x65b0b05195305310)) = box23860_28_gram81_run0 := by decide +kernel

theorem box23860_28_gram81_run : box23860_28_gram80_left.bind (run row23860Orientation.signs 4 0x65b0b05195305310) = box23860_28_gram81_run0 :=
  box23860_28_gram81_run0_eq

def box23860_28_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram81_run0 0 0 1 11 (87970493520372) false).map Grid.toRows)
def box23860_28_gram81_left : Option (Grid 12) := box23860_28_gram81_leftRows.map Grid.ofRows
theorem box23860_28_gram81_left_eq : splitChild? row23860Orientation.signs box23860_28_gram81_run0 0 0 1 11 (87970493520372) false = box23860_28_gram81_left := by decide +kernel

def box23860_28_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram81_run0 0 0 1 11 (87970493520372) true).map Grid.toRows)
def box23860_28_gram81_right : Option (Grid 12) := box23860_28_gram81_rightRows.map Grid.ofRows
theorem box23860_28_gram81_right_eq : splitChild? row23860Orientation.signs box23860_28_gram81_run0 0 0 1 11 (87970493520372) true = box23860_28_gram81_right := by decide +kernel

def box23860_28_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram80_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_28_gram96_run0 : Option (Grid 12) := box23860_28_gram96_run0Rows.map Grid.ofRows
theorem box23860_28_gram96_run0_eq : (box23860_28_gram80_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_28_gram96_run0 := by decide +kernel

theorem box23860_28_gram96_run : box23860_28_gram80_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_28_gram96_run0 :=
  box23860_28_gram96_run0_eq

def box23860_28_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram96_run0 0 0 1 11 (87970493520372) false).map Grid.toRows)
def box23860_28_gram96_left : Option (Grid 12) := box23860_28_gram96_leftRows.map Grid.ofRows
theorem box23860_28_gram96_left_eq : splitChild? row23860Orientation.signs box23860_28_gram96_run0 0 0 1 11 (87970493520372) false = box23860_28_gram96_left := by decide +kernel

def box23860_28_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram96_run0 0 0 1 11 (87970493520372) true).map Grid.toRows)
def box23860_28_gram96_right : Option (Grid 12) := box23860_28_gram96_rightRows.map Grid.ofRows
theorem box23860_28_gram96_right_eq : splitChild? row23860Orientation.signs box23860_28_gram96_run0 0 0 1 11 (87970493520372) true = box23860_28_gram96_right := by decide +kernel

def box23860_28_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_28_gram111_run0 : Option (Grid 12) := box23860_28_gram111_run0Rows.map Grid.ofRows
theorem box23860_28_gram111_run0_eq : (box23860_28_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_28_gram111_run0 := by decide +kernel

theorem box23860_28_gram111_run : box23860_28_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_28_gram111_run0 :=
  box23860_28_gram111_run0_eq

def box23860_28_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram111_run0 0 0 0 5 (188709748560802) false).map Grid.toRows)
def box23860_28_gram111_left : Option (Grid 12) := box23860_28_gram111_leftRows.map Grid.ofRows
theorem box23860_28_gram111_left_eq : splitChild? row23860Orientation.signs box23860_28_gram111_run0 0 0 0 5 (188709748560802) false = box23860_28_gram111_left := by decide +kernel

def box23860_28_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram111_run0 0 0 0 5 (188709748560802) true).map Grid.toRows)
def box23860_28_gram111_right : Option (Grid 12) := box23860_28_gram111_rightRows.map Grid.ofRows
theorem box23860_28_gram111_right_eq : splitChild? row23860Orientation.signs box23860_28_gram111_run0 0 0 0 5 (188709748560802) true = box23860_28_gram111_right := by decide +kernel

def box23860_28_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram111_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051))).map Grid.toRows)
def box23860_28_gram112_run0 : Option (Grid 12) := box23860_28_gram112_run0Rows.map Grid.ofRows
theorem box23860_28_gram112_run0_eq : (box23860_28_gram111_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051)) = box23860_28_gram112_run0 := by decide +kernel

theorem box23860_28_gram112_run : box23860_28_gram111_left.bind (run row23860Orientation.signs 4 0x651061b061b5b051) = box23860_28_gram112_run0 :=
  box23860_28_gram112_run0_eq

def box23860_28_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram112_run0 0 0 1 11 (104113802046281) false).map Grid.toRows)
def box23860_28_gram112_left : Option (Grid 12) := box23860_28_gram112_leftRows.map Grid.ofRows
theorem box23860_28_gram112_left_eq : splitChild? row23860Orientation.signs box23860_28_gram112_run0 0 0 1 11 (104113802046281) false = box23860_28_gram112_left := by decide +kernel

def box23860_28_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram112_run0 0 0 1 11 (104113802046281) true).map Grid.toRows)
def box23860_28_gram112_right : Option (Grid 12) := box23860_28_gram112_rightRows.map Grid.ofRows
theorem box23860_28_gram112_right_eq : splitChild? row23860Orientation.signs box23860_28_gram112_run0 0 0 1 11 (104113802046281) true = box23860_28_gram112_right := by decide +kernel

def box23860_28_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1))).map Grid.toRows)
def box23860_28_gram113_run0 : Option (Grid 12) := box23860_28_gram113_run0Rows.map Grid.ofRows
theorem box23860_28_gram113_run0_eq : (box23860_28_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1)) = box23860_28_gram113_run0 := by decide +kernel

theorem box23860_28_gram113_run : box23860_28_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1) = box23860_28_gram113_run0 :=
  box23860_28_gram113_run0_eq

def box23860_28_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram113_run0 0 0 0 5 (178492270946683) false).map Grid.toRows)
def box23860_28_gram113_left : Option (Grid 12) := box23860_28_gram113_leftRows.map Grid.ofRows
theorem box23860_28_gram113_left_eq : splitChild? row23860Orientation.signs box23860_28_gram113_run0 0 0 0 5 (178492270946683) false = box23860_28_gram113_left := by decide +kernel

def box23860_28_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram113_run0 0 0 0 5 (178492270946683) true).map Grid.toRows)
def box23860_28_gram113_right : Option (Grid 12) := box23860_28_gram113_rightRows.map Grid.ofRows
theorem box23860_28_gram113_right_eq : splitChild? row23860Orientation.signs box23860_28_gram113_run0 0 0 0 5 (178492270946683) true = box23860_28_gram113_right := by decide +kernel

def box23860_28_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram113_right.bind (run row23860Orientation.signs 7 0x8432a5b482534351425121505310))).map Grid.toRows)
def box23860_28_gram121_run0 : Option (Grid 12) := box23860_28_gram121_run0Rows.map Grid.ofRows
theorem box23860_28_gram121_run0_eq : (box23860_28_gram113_right.bind (run row23860Orientation.signs 7 0x8432a5b482534351425121505310)) = box23860_28_gram121_run0 := by decide +kernel

theorem box23860_28_gram121_run : box23860_28_gram113_right.bind (run row23860Orientation.signs 7 0x8432a5b482534351425121505310) = box23860_28_gram121_run0 :=
  box23860_28_gram121_run0_eq

def box23860_28_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram121_run0 0 0 1 11 (98732699204311) false).map Grid.toRows)
def box23860_28_gram121_left : Option (Grid 12) := box23860_28_gram121_leftRows.map Grid.ofRows
theorem box23860_28_gram121_left_eq : splitChild? row23860Orientation.signs box23860_28_gram121_run0 0 0 1 11 (98732699204311) false = box23860_28_gram121_left := by decide +kernel

def box23860_28_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram121_run0 0 0 1 11 (98732699204311) true).map Grid.toRows)
def box23860_28_gram121_right : Option (Grid 12) := box23860_28_gram121_rightRows.map Grid.ofRows
theorem box23860_28_gram121_right_eq : splitChild? row23860Orientation.signs box23860_28_gram121_run0 0 0 1 11 (98732699204311) true = box23860_28_gram121_right := by decide +kernel

def box23860_28_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram112_right.bind (run row23860Orientation.signs 8 0xa5b4ba64605264b0405161b554b1b051))).map Grid.toRows)
def box23860_28_gram134_run0 : Option (Grid 12) := box23860_28_gram134_run0Rows.map Grid.ofRows
theorem box23860_28_gram134_run0_eq : (box23860_28_gram112_right.bind (run row23860Orientation.signs 8 0xa5b4ba64605264b0405161b554b1b051)) = box23860_28_gram134_run0 := by decide +kernel

theorem box23860_28_gram134_run : box23860_28_gram112_right.bind (run row23860Orientation.signs 8 0xa5b4ba64605264b0405161b554b1b051) = box23860_28_gram134_run0 :=
  box23860_28_gram134_run0_eq

def box23860_28_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram134_run0 0 0 0 5 (178492270946683) false).map Grid.toRows)
def box23860_28_gram134_left : Option (Grid 12) := box23860_28_gram134_leftRows.map Grid.ofRows
theorem box23860_28_gram134_left_eq : splitChild? row23860Orientation.signs box23860_28_gram134_run0 0 0 0 5 (178492270946683) false = box23860_28_gram134_left := by decide +kernel

def box23860_28_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram134_run0 0 0 0 5 (178492270946683) true).map Grid.toRows)
def box23860_28_gram134_right : Option (Grid 12) := box23860_28_gram134_rightRows.map Grid.ofRows
theorem box23860_28_gram134_right_eq : splitChild? row23860Orientation.signs box23860_28_gram134_run0 0 0 0 5 (178492270946683) true = box23860_28_gram134_right := by decide +kernel

theorem box23860_28_gram143_run : box23860_28_gram111_right.bind (run row23860Orientation.signs 0 0x0) = box23860_28_gram111_right :=
  run_from_zero row23860Orientation.signs 0 box23860_28_gram111_right

def box23860_28_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram111_right 0 0 1 11 (104113802046281) false).map Grid.toRows)
def box23860_28_gram143_left : Option (Grid 12) := box23860_28_gram143_leftRows.map Grid.ofRows
theorem box23860_28_gram143_left_eq : splitChild? row23860Orientation.signs box23860_28_gram111_right 0 0 1 11 (104113802046281) false = box23860_28_gram143_left := by decide +kernel

def box23860_28_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram111_right 0 0 1 11 (104113802046281) true).map Grid.toRows)
def box23860_28_gram143_right : Option (Grid 12) := box23860_28_gram143_rightRows.map Grid.ofRows
theorem box23860_28_gram143_right_eq : splitChild? row23860Orientation.signs box23860_28_gram111_right 0 0 1 11 (104113802046281) true = box23860_28_gram143_right := by decide +kernel

def box23860_28_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram143_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_28_gram144_run0 : Option (Grid 12) := box23860_28_gram144_run0Rows.map Grid.ofRows
theorem box23860_28_gram144_run0_eq : (box23860_28_gram143_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_28_gram144_run0 := by decide +kernel

theorem box23860_28_gram144_run : box23860_28_gram143_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_28_gram144_run0 :=
  box23860_28_gram144_run0_eq

def box23860_28_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram144_run0 0 0 0 5 (198927226174920) false).map Grid.toRows)
def box23860_28_gram144_left : Option (Grid 12) := box23860_28_gram144_leftRows.map Grid.ofRows
theorem box23860_28_gram144_left_eq : splitChild? row23860Orientation.signs box23860_28_gram144_run0 0 0 0 5 (198927226174920) false = box23860_28_gram144_left := by decide +kernel

def box23860_28_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram144_run0 0 0 0 5 (198927226174920) true).map Grid.toRows)
def box23860_28_gram144_right : Option (Grid 12) := box23860_28_gram144_rightRows.map Grid.ofRows
theorem box23860_28_gram144_right_eq : splitChild? row23860Orientation.signs box23860_28_gram144_run0 0 0 0 5 (198927226174920) true = box23860_28_gram144_right := by decide +kernel

def box23860_28_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram144_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310))).map Grid.toRows)
def box23860_28_gram145_run0 : Option (Grid 12) := box23860_28_gram145_run0Rows.map Grid.ofRows
theorem box23860_28_gram145_run0_eq : (box23860_28_gram144_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310)) = box23860_28_gram145_run0 := by decide +kernel

theorem box23860_28_gram145_run : box23860_28_gram144_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310) = box23860_28_gram145_run0 :=
  box23860_28_gram145_run0_eq

def box23860_28_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram145_run0 0 0 1 11 (98732699204311) false).map Grid.toRows)
def box23860_28_gram145_left : Option (Grid 12) := box23860_28_gram145_leftRows.map Grid.ofRows
theorem box23860_28_gram145_left_eq : splitChild? row23860Orientation.signs box23860_28_gram145_run0 0 0 1 11 (98732699204311) false = box23860_28_gram145_left := by decide +kernel

def box23860_28_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram145_run0 0 0 1 11 (98732699204311) true).map Grid.toRows)
def box23860_28_gram145_right : Option (Grid 12) := box23860_28_gram145_rightRows.map Grid.ofRows
theorem box23860_28_gram145_right_eq : splitChild? row23860Orientation.signs box23860_28_gram145_run0 0 0 1 11 (98732699204311) true = box23860_28_gram145_right := by decide +kernel

def box23860_28_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram144_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_28_gram160_run0 : Option (Grid 12) := box23860_28_gram160_run0Rows.map Grid.ofRows
theorem box23860_28_gram160_run0_eq : (box23860_28_gram144_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_28_gram160_run0 := by decide +kernel

theorem box23860_28_gram160_run : box23860_28_gram144_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_28_gram160_run0 :=
  box23860_28_gram160_run0_eq

def box23860_28_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram160_run0 0 0 1 11 (98732699204311) false).map Grid.toRows)
def box23860_28_gram160_left : Option (Grid 12) := box23860_28_gram160_leftRows.map Grid.ofRows
theorem box23860_28_gram160_left_eq : splitChild? row23860Orientation.signs box23860_28_gram160_run0 0 0 1 11 (98732699204311) false = box23860_28_gram160_left := by decide +kernel

def box23860_28_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram160_run0 0 0 1 11 (98732699204311) true).map Grid.toRows)
def box23860_28_gram160_right : Option (Grid 12) := box23860_28_gram160_rightRows.map Grid.ofRows
theorem box23860_28_gram160_right_eq : splitChild? row23860Orientation.signs box23860_28_gram160_run0 0 0 1 11 (98732699204311) true = box23860_28_gram160_right := by decide +kernel

def box23860_28_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram143_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_28_gram175_run0 : Option (Grid 12) := box23860_28_gram175_run0Rows.map Grid.ofRows
theorem box23860_28_gram175_run0_eq : (box23860_28_gram143_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_28_gram175_run0 := by decide +kernel

theorem box23860_28_gram175_run : box23860_28_gram143_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_28_gram175_run0 :=
  box23860_28_gram175_run0_eq

def box23860_28_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram175_run0 0 0 0 5 (198927226174920) false).map Grid.toRows)
def box23860_28_gram175_left : Option (Grid 12) := box23860_28_gram175_leftRows.map Grid.ofRows
theorem box23860_28_gram175_left_eq : splitChild? row23860Orientation.signs box23860_28_gram175_run0 0 0 0 5 (198927226174920) false = box23860_28_gram175_left := by decide +kernel

def box23860_28_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram175_run0 0 0 0 5 (198927226174920) true).map Grid.toRows)
def box23860_28_gram175_right : Option (Grid 12) := box23860_28_gram175_rightRows.map Grid.ofRows
theorem box23860_28_gram175_right_eq : splitChild? row23860Orientation.signs box23860_28_gram175_run0 0 0 0 5 (198927226174920) true = box23860_28_gram175_right := by decide +kernel

def box23860_28_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram175_right.bind (run row23860Orientation.signs 3 0x845343515310))).map Grid.toRows)
def box23860_28_gram185_run0 : Option (Grid 12) := box23860_28_gram185_run0Rows.map Grid.ofRows
theorem box23860_28_gram185_run0_eq : (box23860_28_gram175_right.bind (run row23860Orientation.signs 3 0x845343515310)) = box23860_28_gram185_run0 := by decide +kernel

theorem box23860_28_gram185_run : box23860_28_gram175_right.bind (run row23860Orientation.signs 3 0x845343515310) = box23860_28_gram185_run0 :=
  box23860_28_gram185_run0_eq

def box23860_28_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram185_run0 0 0 1 11 (109494904888250) false).map Grid.toRows)
def box23860_28_gram185_left : Option (Grid 12) := box23860_28_gram185_leftRows.map Grid.ofRows
theorem box23860_28_gram185_left_eq : splitChild? row23860Orientation.signs box23860_28_gram185_run0 0 0 1 11 (109494904888250) false = box23860_28_gram185_left := by decide +kernel

def box23860_28_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram185_run0 0 0 1 11 (109494904888250) true).map Grid.toRows)
def box23860_28_gram185_right : Option (Grid 12) := box23860_28_gram185_rightRows.map Grid.ofRows
theorem box23860_28_gram185_right_eq : splitChild? row23860Orientation.signs box23860_28_gram185_run0 0 0 1 11 (109494904888250) true = box23860_28_gram185_right := by decide +kernel

def box23860_28_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_28_gram198_run0 : Option (Grid 12) := box23860_28_gram198_run0Rows.map Grid.ofRows
theorem box23860_28_gram198_run0_eq : (box23860_28_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_28_gram198_run0 := by decide +kernel

theorem box23860_28_gram198_run : box23860_28_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_28_gram198_run0 :=
  box23860_28_gram198_run0_eq

def box23860_28_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram198_run0 0 0 1 11 (157924830465975) false).map Grid.toRows)
def box23860_28_gram198_left : Option (Grid 12) := box23860_28_gram198_leftRows.map Grid.ofRows
theorem box23860_28_gram198_left_eq : splitChild? row23860Orientation.signs box23860_28_gram198_run0 0 0 1 11 (157924830465975) false = box23860_28_gram198_left := by decide +kernel

def box23860_28_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram198_run0 0 0 1 11 (157924830465975) true).map Grid.toRows)
def box23860_28_gram198_right : Option (Grid 12) := box23860_28_gram198_rightRows.map Grid.ofRows
theorem box23860_28_gram198_right_eq : splitChild? row23860Orientation.signs box23860_28_gram198_run0 0 0 1 11 (157924830465975) true = box23860_28_gram198_right := by decide +kernel

theorem box23860_28_gram199_run : box23860_28_gram198_left.bind (run row23860Orientation.signs 0 0x0) = box23860_28_gram198_left :=
  run_from_zero row23860Orientation.signs 0 box23860_28_gram198_left

def box23860_28_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram198_left 0 0 0 5 (168274793332565) false).map Grid.toRows)
def box23860_28_gram199_left : Option (Grid 12) := box23860_28_gram199_leftRows.map Grid.ofRows
theorem box23860_28_gram199_left_eq : splitChild? row23860Orientation.signs box23860_28_gram198_left 0 0 0 5 (168274793332565) false = box23860_28_gram199_left := by decide +kernel

def box23860_28_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram198_left 0 0 0 5 (168274793332565) true).map Grid.toRows)
def box23860_28_gram199_right : Option (Grid 12) := box23860_28_gram199_rightRows.map Grid.ofRows
theorem box23860_28_gram199_right_eq : splitChild? row23860Orientation.signs box23860_28_gram198_left 0 0 0 5 (168274793332565) true = box23860_28_gram199_right := by decide +kernel

theorem box23860_28_gram201_run : box23860_28_gram199_right.bind (run row23860Orientation.signs 0 0x0) = box23860_28_gram199_right :=
  run_from_zero row23860Orientation.signs 0 box23860_28_gram199_right

def box23860_28_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram199_right 0 0 1 11 (136400419098097) false).map Grid.toRows)
def box23860_28_gram201_left : Option (Grid 12) := box23860_28_gram201_leftRows.map Grid.ofRows
theorem box23860_28_gram201_left_eq : splitChild? row23860Orientation.signs box23860_28_gram199_right 0 0 1 11 (136400419098097) false = box23860_28_gram201_left := by decide +kernel

def box23860_28_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram199_right 0 0 1 11 (136400419098097) true).map Grid.toRows)
def box23860_28_gram201_right : Option (Grid 12) := box23860_28_gram201_rightRows.map Grid.ofRows
theorem box23860_28_gram201_right_eq : splitChild? row23860Orientation.signs box23860_28_gram199_right 0 0 1 11 (136400419098097) true = box23860_28_gram201_right := by decide +kernel

def box23860_28_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram201_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_28_gram202_run0 : Option (Grid 12) := box23860_28_gram202_run0Rows.map Grid.ofRows
theorem box23860_28_gram202_run0_eq : (box23860_28_gram201_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_28_gram202_run0 := by decide +kernel

theorem box23860_28_gram202_run : box23860_28_gram201_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_28_gram202_run0 :=
  box23860_28_gram202_run0_eq

def box23860_28_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram202_run0 0 0 0 5 (188709748560802) false).map Grid.toRows)
def box23860_28_gram202_left : Option (Grid 12) := box23860_28_gram202_leftRows.map Grid.ofRows
theorem box23860_28_gram202_left_eq : splitChild? row23860Orientation.signs box23860_28_gram202_run0 0 0 0 5 (188709748560802) false = box23860_28_gram202_left := by decide +kernel

def box23860_28_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram202_run0 0 0 0 5 (188709748560802) true).map Grid.toRows)
def box23860_28_gram202_right : Option (Grid 12) := box23860_28_gram202_rightRows.map Grid.ofRows
theorem box23860_28_gram202_right_eq : splitChild? row23860Orientation.signs box23860_28_gram202_run0 0 0 0 5 (188709748560802) true = box23860_28_gram202_right := by decide +kernel

def box23860_28_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram202_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23860_28_gram210_run0 : Option (Grid 12) := box23860_28_gram210_run0Rows.map Grid.ofRows
theorem box23860_28_gram210_run0_eq : (box23860_28_gram202_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_28_gram210_run0 := by decide +kernel

theorem box23860_28_gram210_run : box23860_28_gram202_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_28_gram210_run0 :=
  box23860_28_gram210_run0_eq

def box23860_28_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram210_run0 0 0 1 11 (125638213414158) false).map Grid.toRows)
def box23860_28_gram210_left : Option (Grid 12) := box23860_28_gram210_leftRows.map Grid.ofRows
theorem box23860_28_gram210_left_eq : splitChild? row23860Orientation.signs box23860_28_gram210_run0 0 0 1 11 (125638213414158) false = box23860_28_gram210_left := by decide +kernel

def box23860_28_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram210_run0 0 0 1 11 (125638213414158) true).map Grid.toRows)
def box23860_28_gram210_right : Option (Grid 12) := box23860_28_gram210_rightRows.map Grid.ofRows
theorem box23860_28_gram210_right_eq : splitChild? row23860Orientation.signs box23860_28_gram210_run0 0 0 1 11 (125638213414158) true = box23860_28_gram210_right := by decide +kernel

def box23860_28_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_28_gram210_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_28_gram211_run0 : Option (Grid 12) := box23860_28_gram211_run0Rows.map Grid.ofRows
theorem box23860_28_gram211_run0_eq : (box23860_28_gram210_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_28_gram211_run0 := by decide +kernel

theorem box23860_28_gram211_run : box23860_28_gram210_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_28_gram211_run0 :=
  box23860_28_gram211_run0_eq

def box23860_28_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram211_run0 0 0 0 5 (198927226174920) false).map Grid.toRows)
def box23860_28_gram211_left : Option (Grid 12) := box23860_28_gram211_leftRows.map Grid.ofRows
theorem box23860_28_gram211_left_eq : splitChild? row23860Orientation.signs box23860_28_gram211_run0 0 0 0 5 (198927226174920) false = box23860_28_gram211_left := by decide +kernel

def box23860_28_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_28_gram211_run0 0 0 0 5 (198927226174920) true).map Grid.toRows)
def box23860_28_gram211_right : Option (Grid 12) := box23860_28_gram211_rightRows.map Grid.ofRows
theorem box23860_28_gram211_right_eq : splitChild? row23860Orientation.signs box23860_28_gram211_run0 0 0 0 5 (198927226174920) true = box23860_28_gram211_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
