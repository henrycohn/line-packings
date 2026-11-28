module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box23072_12_start : Option (Grid 12) := box23072_12_startRows.map Grid.ofRows
theorem box23072_12_start_eq : (some (angleStart row23072Pattern row23072Cuts (208221114021707, 208590549928640))) = box23072_12_start := by decide +kernel

def box23072_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_start.bind (run row23072Orientation.signs 13 0x8051502121303210a064215364902130321064a9b1857185a062))).map Grid.toRows)
def box23072_12_gram0_run0 : Option (Grid 12) := box23072_12_gram0_run0Rows.map Grid.ofRows
theorem box23072_12_gram0_run0_eq : (box23072_12_start.bind (run row23072Orientation.signs 13 0x8051502121303210a064215364902130321064a9b1857185a062)) = box23072_12_gram0_run0 := by decide +kernel

theorem box23072_12_gram0_run : box23072_12_start.bind (run row23072Orientation.signs 13 0x8051502121303210a064215364902130321064a9b1857185a062) = box23072_12_gram0_run0 :=
  box23072_12_gram0_run0_eq

def box23072_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram0_run0 0 0 1 11 (115134239152676) false).map Grid.toRows)
def box23072_12_gram0_left : Option (Grid 12) := box23072_12_gram0_leftRows.map Grid.ofRows
theorem box23072_12_gram0_left_eq : splitChild? row23072Orientation.signs box23072_12_gram0_run0 0 0 1 11 (115134239152676) false = box23072_12_gram0_left := by decide +kernel

def box23072_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram0_run0 0 0 1 11 (115134239152676) true).map Grid.toRows)
def box23072_12_gram0_right : Option (Grid 12) := box23072_12_gram0_rightRows.map Grid.ofRows
theorem box23072_12_gram0_right_eq : splitChild? row23072Orientation.signs box23072_12_gram0_run0 0 0 1 11 (115134239152676) true = box23072_12_gram0_right := by decide +kernel

def box23072_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram0_left.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box23072_12_gram1_run0 : Option (Grid 12) := box23072_12_gram1_run0Rows.map Grid.ofRows
theorem box23072_12_gram1_run0_eq : (box23072_12_gram0_left.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box23072_12_gram1_run0 := by decide +kernel

theorem box23072_12_gram1_run : box23072_12_gram0_left.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153) = box23072_12_gram1_run0 :=
  box23072_12_gram1_run0_eq

def box23072_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_run0 0 0 1 11 (70861200318567) false).map Grid.toRows)
def box23072_12_gram1_left : Option (Grid 12) := box23072_12_gram1_leftRows.map Grid.ofRows
theorem box23072_12_gram1_left_eq : splitChild? row23072Orientation.signs box23072_12_gram1_run0 0 0 1 11 (70861200318567) false = box23072_12_gram1_left := by decide +kernel

def box23072_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_run0 0 0 1 11 (70861200318567) true).map Grid.toRows)
def box23072_12_gram1_right : Option (Grid 12) := box23072_12_gram1_rightRows.map Grid.ofRows
theorem box23072_12_gram1_right_eq : splitChild? row23072Orientation.signs box23072_12_gram1_run0 0 0 1 11 (70861200318567) true = box23072_12_gram1_right := by decide +kernel

theorem box23072_12_gram13_run : box23072_12_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram1_right

def box23072_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_right 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box23072_12_gram13_left : Option (Grid 12) := box23072_12_gram13_leftRows.map Grid.ofRows
theorem box23072_12_gram13_left_eq : splitChild? row23072Orientation.signs box23072_12_gram1_right 0 0 0 5 (165627414455267) false = box23072_12_gram13_left := by decide +kernel

def box23072_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram1_right 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box23072_12_gram13_right : Option (Grid 12) := box23072_12_gram13_rightRows.map Grid.ofRows
theorem box23072_12_gram13_right_eq : splitChild? row23072Orientation.signs box23072_12_gram1_right 0 0 0 5 (165627414455267) true = box23072_12_gram13_right := by decide +kernel

theorem box23072_12_gram15_run : box23072_12_gram13_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram13_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram13_right

def box23072_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram13_right 0 0 1 11 (92997719735621) false).map Grid.toRows)
def box23072_12_gram15_left : Option (Grid 12) := box23072_12_gram15_leftRows.map Grid.ofRows
theorem box23072_12_gram15_left_eq : splitChild? row23072Orientation.signs box23072_12_gram13_right 0 0 1 11 (92997719735621) false = box23072_12_gram15_left := by decide +kernel

def box23072_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram13_right 0 0 1 11 (92997719735621) true).map Grid.toRows)
def box23072_12_gram15_right : Option (Grid 12) := box23072_12_gram15_rightRows.map Grid.ofRows
theorem box23072_12_gram15_right_eq : splitChild? row23072Orientation.signs box23072_12_gram13_right 0 0 1 11 (92997719735621) true = box23072_12_gram15_right := by decide +kernel

theorem box23072_12_gram27_run : box23072_12_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram15_right

def box23072_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram15_right 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box23072_12_gram27_left : Option (Grid 12) := box23072_12_gram27_leftRows.map Grid.ofRows
theorem box23072_12_gram27_left_eq : splitChild? row23072Orientation.signs box23072_12_gram15_right 0 0 0 5 (187108982191953) false = box23072_12_gram27_left := by decide +kernel

def box23072_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram15_right 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box23072_12_gram27_right : Option (Grid 12) := box23072_12_gram27_rightRows.map Grid.ofRows
theorem box23072_12_gram27_right_eq : splitChild? row23072Orientation.signs box23072_12_gram15_right 0 0 0 5 (187108982191953) true = box23072_12_gram27_right := by decide +kernel

def box23072_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram27_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23072_12_gram37_run0 : Option (Grid 12) := box23072_12_gram37_run0Rows.map Grid.ofRows
theorem box23072_12_gram37_run0_eq : (box23072_12_gram27_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_12_gram37_run0 := by decide +kernel

theorem box23072_12_gram37_run : box23072_12_gram27_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_12_gram37_run0 :=
  box23072_12_gram37_run0_eq

def box23072_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram37_run0 0 0 1 11 (104065979444148) false).map Grid.toRows)
def box23072_12_gram37_left : Option (Grid 12) := box23072_12_gram37_leftRows.map Grid.ofRows
theorem box23072_12_gram37_left_eq : splitChild? row23072Orientation.signs box23072_12_gram37_run0 0 0 1 11 (104065979444148) false = box23072_12_gram37_left := by decide +kernel

def box23072_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram37_run0 0 0 1 11 (104065979444148) true).map Grid.toRows)
def box23072_12_gram37_right : Option (Grid 12) := box23072_12_gram37_rightRows.map Grid.ofRows
theorem box23072_12_gram37_right_eq : splitChild? row23072Orientation.signs box23072_12_gram37_run0 0 0 1 11 (104065979444148) true = box23072_12_gram37_right := by decide +kernel

def box23072_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215332102153))).map Grid.toRows)
def box23072_12_gram62_run0 : Option (Grid 12) := box23072_12_gram62_run0Rows.map Grid.ofRows
theorem box23072_12_gram62_run0_eq : (box23072_12_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215332102153)) = box23072_12_gram62_run0 := by decide +kernel

theorem box23072_12_gram62_run : box23072_12_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215332102153) = box23072_12_gram62_run0 :=
  box23072_12_gram62_run0_eq

def box23072_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram62_run0 0 0 1 11 (159407277986785) false).map Grid.toRows)
def box23072_12_gram62_left : Option (Grid 12) := box23072_12_gram62_leftRows.map Grid.ofRows
theorem box23072_12_gram62_left_eq : splitChild? row23072Orientation.signs box23072_12_gram62_run0 0 0 1 11 (159407277986785) false = box23072_12_gram62_left := by decide +kernel

def box23072_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram62_run0 0 0 1 11 (159407277986785) true).map Grid.toRows)
def box23072_12_gram62_right : Option (Grid 12) := box23072_12_gram62_rightRows.map Grid.ofRows
theorem box23072_12_gram62_right_eq : splitChild? row23072Orientation.signs box23072_12_gram62_run0 0 0 1 11 (159407277986785) true = box23072_12_gram62_right := by decide +kernel

theorem box23072_12_gram63_run : box23072_12_gram62_left.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram62_left :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram62_left

def box23072_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram62_left 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box23072_12_gram63_left : Option (Grid 12) := box23072_12_gram63_leftRows.map Grid.ofRows
theorem box23072_12_gram63_left_eq : splitChild? row23072Orientation.signs box23072_12_gram62_left 0 0 0 5 (165627414455267) false = box23072_12_gram63_left := by decide +kernel

def box23072_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram62_left 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box23072_12_gram63_right : Option (Grid 12) := box23072_12_gram63_rightRows.map Grid.ofRows
theorem box23072_12_gram63_right_eq : splitChild? row23072Orientation.signs box23072_12_gram62_left 0 0 0 5 (165627414455267) true = box23072_12_gram63_right := by decide +kernel

theorem box23072_12_gram65_run : box23072_12_gram63_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram63_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram63_right

def box23072_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram63_right 0 0 1 11 (137270758569730) false).map Grid.toRows)
def box23072_12_gram65_left : Option (Grid 12) := box23072_12_gram65_leftRows.map Grid.ofRows
theorem box23072_12_gram65_left_eq : splitChild? row23072Orientation.signs box23072_12_gram63_right 0 0 1 11 (137270758569730) false = box23072_12_gram65_left := by decide +kernel

def box23072_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram63_right 0 0 1 11 (137270758569730) true).map Grid.toRows)
def box23072_12_gram65_right : Option (Grid 12) := box23072_12_gram65_rightRows.map Grid.ofRows
theorem box23072_12_gram65_right_eq : splitChild? row23072Orientation.signs box23072_12_gram63_right 0 0 1 11 (137270758569730) true = box23072_12_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
