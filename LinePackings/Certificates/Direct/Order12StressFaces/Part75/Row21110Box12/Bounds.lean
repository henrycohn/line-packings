module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21110_12_start : Option (Grid 12) := box21110_12_startRows.map Grid.ofRows
theorem box21110_12_start_eq : (some (angleStart row21110Pattern row21110Cuts (208221114021707, 208590549928640))) = box21110_12_start := by decide +kernel

def box21110_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_start.bind (run row21110Orientation.signs 5 0x90438531614054206310))).map Grid.toRows)
def box21110_12_gram0_run0 : Option (Grid 12) := box21110_12_gram0_run0Rows.map Grid.ofRows
theorem box21110_12_gram0_run0_eq : (box21110_12_start.bind (run row21110Orientation.signs 5 0x90438531614054206310)) = box21110_12_gram0_run0 := by decide +kernel

theorem box21110_12_gram0_run : box21110_12_start.bind (run row21110Orientation.signs 5 0x90438531614054206310) = box21110_12_gram0_run0 :=
  box21110_12_gram0_run0_eq

def box21110_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram0_run0 0 0 0 7 (128994835126500) false).map Grid.toRows)
def box21110_12_gram0_left : Option (Grid 12) := box21110_12_gram0_leftRows.map Grid.ofRows
theorem box21110_12_gram0_left_eq : splitChild? row21110Orientation.signs box21110_12_gram0_run0 0 0 0 7 (128994835126500) false = box21110_12_gram0_left := by decide +kernel

def box21110_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram0_run0 0 0 0 7 (128994835126500) true).map Grid.toRows)
def box21110_12_gram0_right : Option (Grid 12) := box21110_12_gram0_rightRows.map Grid.ofRows
theorem box21110_12_gram0_right_eq : splitChild? row21110Orientation.signs box21110_12_gram0_run0 0 0 0 7 (128994835126500) true = box21110_12_gram0_right := by decide +kernel

def box21110_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130))).map Grid.toRows)
def box21110_12_gram4_run0 : Option (Grid 12) := box21110_12_gram4_run0Rows.map Grid.ofRows
theorem box21110_12_gram4_run0_eq : (box21110_12_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130)) = box21110_12_gram4_run0 := by decide +kernel

theorem box21110_12_gram4_run : box21110_12_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130) = box21110_12_gram4_run0 :=
  box21110_12_gram4_run0_eq

def box21110_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_run0 0 0 0 7 (168792692527570) false).map Grid.toRows)
def box21110_12_gram4_left : Option (Grid 12) := box21110_12_gram4_leftRows.map Grid.ofRows
theorem box21110_12_gram4_left_eq : splitChild? row21110Orientation.signs box21110_12_gram4_run0 0 0 0 7 (168792692527570) false = box21110_12_gram4_left := by decide +kernel

def box21110_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_run0 0 0 0 7 (168792692527570) true).map Grid.toRows)
def box21110_12_gram4_right : Option (Grid 12) := box21110_12_gram4_rightRows.map Grid.ofRows
theorem box21110_12_gram4_right_eq : splitChild? row21110Orientation.signs box21110_12_gram4_run0 0 0 0 7 (168792692527570) true = box21110_12_gram4_right := by decide +kernel

theorem box21110_12_gram5_run : box21110_12_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram4_left

def box21110_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_left 0 0 1 2 (85844007672361) false).map Grid.toRows)
def box21110_12_gram5_left : Option (Grid 12) := box21110_12_gram5_leftRows.map Grid.ofRows
theorem box21110_12_gram5_left_eq : splitChild? row21110Orientation.signs box21110_12_gram4_left 0 0 1 2 (85844007672361) false = box21110_12_gram5_left := by decide +kernel

def box21110_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_left 0 0 1 2 (85844007672361) true).map Grid.toRows)
def box21110_12_gram5_right : Option (Grid 12) := box21110_12_gram5_rightRows.map Grid.ofRows
theorem box21110_12_gram5_right_eq : splitChild? row21110Orientation.signs box21110_12_gram4_left 0 0 1 2 (85844007672361) true = box21110_12_gram5_right := by decide +kernel

def box21110_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram5_left.bind (run row21110Orientation.signs 15 0x215353215410321021535321502132102153532132102153532132102153))).map Grid.toRows)
def box21110_12_gram6_run0 : Option (Grid 12) := box21110_12_gram6_run0Rows.map Grid.ofRows
theorem box21110_12_gram6_run0_eq : (box21110_12_gram5_left.bind (run row21110Orientation.signs 15 0x215353215410321021535321502132102153532132102153532132102153)) = box21110_12_gram6_run0 := by decide +kernel

theorem box21110_12_gram6_run : box21110_12_gram5_left.bind (run row21110Orientation.signs 15 0x215353215410321021535321502132102153532132102153532132102153) = box21110_12_gram6_run0 :=
  box21110_12_gram6_run0_eq

def box21110_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_run0 0 0 0 7 (148893763827035) false).map Grid.toRows)
def box21110_12_gram6_left : Option (Grid 12) := box21110_12_gram6_leftRows.map Grid.ofRows
theorem box21110_12_gram6_left_eq : splitChild? row21110Orientation.signs box21110_12_gram6_run0 0 0 0 7 (148893763827035) false = box21110_12_gram6_left := by decide +kernel

def box21110_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_run0 0 0 0 7 (148893763827035) true).map Grid.toRows)
def box21110_12_gram6_right : Option (Grid 12) := box21110_12_gram6_rightRows.map Grid.ofRows
theorem box21110_12_gram6_right_eq : splitChild? row21110Orientation.signs box21110_12_gram6_run0 0 0 0 7 (148893763827035) true = box21110_12_gram6_right := by decide +kernel

theorem box21110_12_gram10_run : box21110_12_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram6_right

def box21110_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_right 0 0 1 2 (70784755447350) false).map Grid.toRows)
def box21110_12_gram10_left : Option (Grid 12) := box21110_12_gram10_leftRows.map Grid.ofRows
theorem box21110_12_gram10_left_eq : splitChild? row21110Orientation.signs box21110_12_gram6_right 0 0 1 2 (70784755447350) false = box21110_12_gram10_left := by decide +kernel

def box21110_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram6_right 0 0 1 2 (70784755447350) true).map Grid.toRows)
def box21110_12_gram10_right : Option (Grid 12) := box21110_12_gram10_rightRows.map Grid.ofRows
theorem box21110_12_gram10_right_eq : splitChild? row21110Orientation.signs box21110_12_gram6_right 0 0 1 2 (70784755447350) true = box21110_12_gram10_right := by decide +kernel

def box21110_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram10_right.bind (run row21110Orientation.signs 13 0xa0519041a1549132a45154109273925373215321502171203210))).map Grid.toRows)
def box21110_12_gram12_run0 : Option (Grid 12) := box21110_12_gram12_run0Rows.map Grid.ofRows
theorem box21110_12_gram12_run0_eq : (box21110_12_gram10_right.bind (run row21110Orientation.signs 13 0xa0519041a1549132a45154109273925373215321502171203210)) = box21110_12_gram12_run0 := by decide +kernel

theorem box21110_12_gram12_run : box21110_12_gram10_right.bind (run row21110Orientation.signs 13 0xa0519041a1549132a45154109273925373215321502171203210) = box21110_12_gram12_run0 :=
  box21110_12_gram12_run0_eq

def box21110_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram12_run0 0 0 0 7 (158843228177302) false).map Grid.toRows)
def box21110_12_gram12_left : Option (Grid 12) := box21110_12_gram12_leftRows.map Grid.ofRows
theorem box21110_12_gram12_left_eq : splitChild? row21110Orientation.signs box21110_12_gram12_run0 0 0 0 7 (158843228177302) false = box21110_12_gram12_left := by decide +kernel

def box21110_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram12_run0 0 0 0 7 (158843228177302) true).map Grid.toRows)
def box21110_12_gram12_right : Option (Grid 12) := box21110_12_gram12_rightRows.map Grid.ofRows
theorem box21110_12_gram12_right_eq : splitChild? row21110Orientation.signs box21110_12_gram12_run0 0 0 0 7 (158843228177302) true = box21110_12_gram12_right := by decide +kernel

theorem box21110_12_gram34_run : box21110_12_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram4_right

def box21110_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_right 0 0 1 2 (85844007672361) false).map Grid.toRows)
def box21110_12_gram34_left : Option (Grid 12) := box21110_12_gram34_leftRows.map Grid.ofRows
theorem box21110_12_gram34_left_eq : splitChild? row21110Orientation.signs box21110_12_gram4_right 0 0 1 2 (85844007672361) false = box21110_12_gram34_left := by decide +kernel

def box21110_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram4_right 0 0 1 2 (85844007672361) true).map Grid.toRows)
def box21110_12_gram34_right : Option (Grid 12) := box21110_12_gram34_rightRows.map Grid.ofRows
theorem box21110_12_gram34_right_eq : splitChild? row21110Orientation.signs box21110_12_gram4_right 0 0 1 2 (85844007672361) true = box21110_12_gram34_right := by decide +kernel

def box21110_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram34_left.bind (run row21110Orientation.signs 13 0x2153532132102153532132102153532132102153532132102153))).map Grid.toRows)
def box21110_12_gram35_run0 : Option (Grid 12) := box21110_12_gram35_run0Rows.map Grid.ofRows
theorem box21110_12_gram35_run0_eq : (box21110_12_gram34_left.bind (run row21110Orientation.signs 13 0x2153532132102153532132102153532132102153532132102153)) = box21110_12_gram35_run0 := by decide +kernel

theorem box21110_12_gram35_run : box21110_12_gram34_left.bind (run row21110Orientation.signs 13 0x2153532132102153532132102153532132102153532132102153) = box21110_12_gram35_run0 :=
  box21110_12_gram35_run0_eq

def box21110_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_run0 0 0 0 7 (188691621228105) false).map Grid.toRows)
def box21110_12_gram35_left : Option (Grid 12) := box21110_12_gram35_leftRows.map Grid.ofRows
theorem box21110_12_gram35_left_eq : splitChild? row21110Orientation.signs box21110_12_gram35_run0 0 0 0 7 (188691621228105) false = box21110_12_gram35_left := by decide +kernel

def box21110_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_run0 0 0 0 7 (188691621228105) true).map Grid.toRows)
def box21110_12_gram35_right : Option (Grid 12) := box21110_12_gram35_rightRows.map Grid.ofRows
theorem box21110_12_gram35_right_eq : splitChild? row21110Orientation.signs box21110_12_gram35_run0 0 0 0 7 (188691621228105) true = box21110_12_gram35_right := by decide +kernel

theorem box21110_12_gram36_run : box21110_12_gram35_left.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram35_left :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram35_left

def box21110_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_left 0 0 1 2 (70784755447350) false).map Grid.toRows)
def box21110_12_gram36_left : Option (Grid 12) := box21110_12_gram36_leftRows.map Grid.ofRows
theorem box21110_12_gram36_left_eq : splitChild? row21110Orientation.signs box21110_12_gram35_left 0 0 1 2 (70784755447350) false = box21110_12_gram36_left := by decide +kernel

def box21110_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_left 0 0 1 2 (70784755447350) true).map Grid.toRows)
def box21110_12_gram36_right : Option (Grid 12) := box21110_12_gram36_rightRows.map Grid.ofRows
theorem box21110_12_gram36_right_eq : splitChild? row21110Orientation.signs box21110_12_gram35_left 0 0 1 2 (70784755447350) true = box21110_12_gram36_right := by decide +kernel

def box21110_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram36_right.bind (run row21110Orientation.signs 21 0x605265216140654360526521634061406052a051a1549054654396425410925353215021634042103210))).map Grid.toRows)
def box21110_12_gram38_run0 : Option (Grid 12) := box21110_12_gram38_run0Rows.map Grid.ofRows
theorem box21110_12_gram38_run0_eq : (box21110_12_gram36_right.bind (run row21110Orientation.signs 21 0x605265216140654360526521634061406052a051a1549054654396425410925353215021634042103210)) = box21110_12_gram38_run0 := by decide +kernel

theorem box21110_12_gram38_run : box21110_12_gram36_right.bind (run row21110Orientation.signs 21 0x605265216140654360526521634061406052a051a1549054654396425410925353215021634042103210) = box21110_12_gram38_run0 :=
  box21110_12_gram38_run0_eq

def box21110_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram38_run0 0 0 0 7 (178742156877837) false).map Grid.toRows)
def box21110_12_gram38_left : Option (Grid 12) := box21110_12_gram38_leftRows.map Grid.ofRows
theorem box21110_12_gram38_left_eq : splitChild? row21110Orientation.signs box21110_12_gram38_run0 0 0 0 7 (178742156877837) false = box21110_12_gram38_left := by decide +kernel

def box21110_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram38_run0 0 0 0 7 (178742156877837) true).map Grid.toRows)
def box21110_12_gram38_right : Option (Grid 12) := box21110_12_gram38_rightRows.map Grid.ofRows
theorem box21110_12_gram38_right_eq : splitChild? row21110Orientation.signs box21110_12_gram38_run0 0 0 0 7 (178742156877837) true = box21110_12_gram38_right := by decide +kernel

theorem box21110_12_gram51_run : box21110_12_gram35_right.bind (run row21110Orientation.signs 0 0x0) = box21110_12_gram35_right :=
  run_from_zero row21110Orientation.signs 0 box21110_12_gram35_right

def box21110_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_right 0 0 1 2 (70784755447350) false).map Grid.toRows)
def box21110_12_gram51_left : Option (Grid 12) := box21110_12_gram51_leftRows.map Grid.ofRows
theorem box21110_12_gram51_left_eq : splitChild? row21110Orientation.signs box21110_12_gram35_right 0 0 1 2 (70784755447350) false = box21110_12_gram51_left := by decide +kernel

def box21110_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram35_right 0 0 1 2 (70784755447350) true).map Grid.toRows)
def box21110_12_gram51_right : Option (Grid 12) := box21110_12_gram51_rightRows.map Grid.ofRows
theorem box21110_12_gram51_right_eq : splitChild? row21110Orientation.signs box21110_12_gram35_right 0 0 1 2 (70784755447350) true = box21110_12_gram51_right := by decide +kernel

def box21110_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram51_right.bind (run row21110Orientation.signs 9 0x605284536543853263405410532150213210))).map Grid.toRows)
def box21110_12_gram53_run0 : Option (Grid 12) := box21110_12_gram53_run0Rows.map Grid.ofRows
theorem box21110_12_gram53_run0_eq : (box21110_12_gram51_right.bind (run row21110Orientation.signs 9 0x605284536543853263405410532150213210)) = box21110_12_gram53_run0 := by decide +kernel

theorem box21110_12_gram53_run : box21110_12_gram51_right.bind (run row21110Orientation.signs 9 0x605284536543853263405410532150213210) = box21110_12_gram53_run0 :=
  box21110_12_gram53_run0_eq

def box21110_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram53_run0 0 0 0 7 (198641085578372) false).map Grid.toRows)
def box21110_12_gram53_left : Option (Grid 12) := box21110_12_gram53_leftRows.map Grid.ofRows
theorem box21110_12_gram53_left_eq : splitChild? row21110Orientation.signs box21110_12_gram53_run0 0 0 0 7 (198641085578372) false = box21110_12_gram53_left := by decide +kernel

def box21110_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram53_run0 0 0 0 7 (198641085578372) true).map Grid.toRows)
def box21110_12_gram53_right : Option (Grid 12) := box21110_12_gram53_rightRows.map Grid.ofRows
theorem box21110_12_gram53_right_eq : splitChild? row21110Orientation.signs box21110_12_gram53_run0 0 0 0 7 (198641085578372) true = box21110_12_gram53_right := by decide +kernel

def box21110_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram34_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210))).map Grid.toRows)
def box21110_12_gram66_run0 : Option (Grid 12) := box21110_12_gram66_run0Rows.map Grid.ofRows
theorem box21110_12_gram66_run0_eq : (box21110_12_gram34_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210)) = box21110_12_gram66_run0 := by decide +kernel

theorem box21110_12_gram66_run : box21110_12_gram34_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210) = box21110_12_gram66_run0 :=
  box21110_12_gram66_run0_eq

def box21110_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram66_run0 0 0 0 7 (188691621228105) false).map Grid.toRows)
def box21110_12_gram66_left : Option (Grid 12) := box21110_12_gram66_leftRows.map Grid.ofRows
theorem box21110_12_gram66_left_eq : splitChild? row21110Orientation.signs box21110_12_gram66_run0 0 0 0 7 (188691621228105) false = box21110_12_gram66_left := by decide +kernel

def box21110_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram66_run0 0 0 0 7 (188691621228105) true).map Grid.toRows)
def box21110_12_gram66_right : Option (Grid 12) := box21110_12_gram66_rightRows.map Grid.ofRows
theorem box21110_12_gram66_right_eq : splitChild? row21110Orientation.signs box21110_12_gram66_run0 0 0 0 7 (188691621228105) true = box21110_12_gram66_right := by decide +kernel

def box21110_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_12_gram66_right.bind (run row21110Orientation.signs 1 0x7320))).map Grid.toRows)
def box21110_12_gram78_run0 : Option (Grid 12) := box21110_12_gram78_run0Rows.map Grid.ofRows
theorem box21110_12_gram78_run0_eq : (box21110_12_gram66_right.bind (run row21110Orientation.signs 1 0x7320)) = box21110_12_gram78_run0 := by decide +kernel

theorem box21110_12_gram78_run : box21110_12_gram66_right.bind (run row21110Orientation.signs 1 0x7320) = box21110_12_gram78_run0 :=
  box21110_12_gram78_run0_eq

def box21110_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram78_run0 0 0 1 2 (95883614723399) false).map Grid.toRows)
def box21110_12_gram78_left : Option (Grid 12) := box21110_12_gram78_leftRows.map Grid.ofRows
theorem box21110_12_gram78_left_eq : splitChild? row21110Orientation.signs box21110_12_gram78_run0 0 0 1 2 (95883614723399) false = box21110_12_gram78_left := by decide +kernel

def box21110_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_12_gram78_run0 0 0 1 2 (95883614723399) true).map Grid.toRows)
def box21110_12_gram78_right : Option (Grid 12) := box21110_12_gram78_rightRows.map Grid.ofRows
theorem box21110_12_gram78_right_eq : splitChild? row21110Orientation.signs box21110_12_gram78_run0 0 0 1 2 (95883614723399) true = box21110_12_gram78_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
