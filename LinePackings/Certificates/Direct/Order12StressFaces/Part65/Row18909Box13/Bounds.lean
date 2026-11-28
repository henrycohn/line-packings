module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box18909_13_start : Option (Grid 12) := box18909_13_startRows.map Grid.ofRows
theorem box18909_13_start_eq : (some (angleStart row18909Pattern row18909Cuts (208590549928640, 208959985835573))) = box18909_13_start := by decide +kernel

def box18909_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210))).map Grid.toRows)
def box18909_13_gram0_run0 : Option (Grid 12) := box18909_13_gram0_run0Rows.map Grid.ofRows
theorem box18909_13_gram0_run0_eq : (box18909_13_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210)) = box18909_13_gram0_run0 := by decide +kernel

theorem box18909_13_gram0_run : box18909_13_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210) = box18909_13_gram0_run0 :=
  box18909_13_gram0_run0_eq

def box18909_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram0_run0 0 0 5 9 (69696211354402) false).map Grid.toRows)
def box18909_13_gram0_left : Option (Grid 12) := box18909_13_gram0_leftRows.map Grid.ofRows
theorem box18909_13_gram0_left_eq : splitChild? row18909Orientation.signs box18909_13_gram0_run0 0 0 5 9 (69696211354402) false = box18909_13_gram0_left := by decide +kernel

def box18909_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram0_run0 0 0 5 9 (69696211354402) true).map Grid.toRows)
def box18909_13_gram0_right : Option (Grid 12) := box18909_13_gram0_rightRows.map Grid.ofRows
theorem box18909_13_gram0_right_eq : splitChild? row18909Orientation.signs box18909_13_gram0_run0 0 0 5 9 (69696211354402) true = box18909_13_gram0_right := by decide +kernel

def box18909_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram0_left.bind (run row18909Orientation.signs 14 0x60525021823021303210725321532130321021532130321021533210))).map Grid.toRows)
def box18909_13_gram1_run0 : Option (Grid 12) := box18909_13_gram1_run0Rows.map Grid.ofRows
theorem box18909_13_gram1_run0_eq : (box18909_13_gram0_left.bind (run row18909Orientation.signs 14 0x60525021823021303210725321532130321021532130321021533210)) = box18909_13_gram1_run0 := by decide +kernel

theorem box18909_13_gram1_run : box18909_13_gram0_left.bind (run row18909Orientation.signs 14 0x60525021823021303210725321532130321021532130321021533210) = box18909_13_gram1_run0 :=
  box18909_13_gram1_run0_eq

def box18909_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram1_run0 0 0 3 9 (-101745462568039) false).map Grid.toRows)
def box18909_13_gram1_left : Option (Grid 12) := box18909_13_gram1_leftRows.map Grid.ofRows
theorem box18909_13_gram1_left_eq : splitChild? row18909Orientation.signs box18909_13_gram1_run0 0 0 3 9 (-101745462568039) false = box18909_13_gram1_left := by decide +kernel

def box18909_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram1_run0 0 0 3 9 (-101745462568039) true).map Grid.toRows)
def box18909_13_gram1_right : Option (Grid 12) := box18909_13_gram1_rightRows.map Grid.ofRows
theorem box18909_13_gram1_right_eq : splitChild? row18909Orientation.signs box18909_13_gram1_run0 0 0 3 9 (-101745462568039) true = box18909_13_gram1_right := by decide +kernel

theorem box18909_13_gram25_run : box18909_13_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram1_right

def box18909_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram1_right 0 0 5 9 (1415371752278) false).map Grid.toRows)
def box18909_13_gram25_left : Option (Grid 12) := box18909_13_gram25_leftRows.map Grid.ofRows
theorem box18909_13_gram25_left_eq : splitChild? row18909Orientation.signs box18909_13_gram1_right 0 0 5 9 (1415371752278) false = box18909_13_gram25_left := by decide +kernel

def box18909_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram1_right 0 0 5 9 (1415371752278) true).map Grid.toRows)
def box18909_13_gram25_right : Option (Grid 12) := box18909_13_gram25_rightRows.map Grid.ofRows
theorem box18909_13_gram25_right_eq : splitChild? row18909Orientation.signs box18909_13_gram1_right 0 0 5 9 (1415371752278) true = box18909_13_gram25_right := by decide +kernel

def box18909_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram25_left.bind (run row18909Orientation.signs 7 0x9175759191759062759191759253))).map Grid.toRows)
def box18909_13_gram26_run0 : Option (Grid 12) := box18909_13_gram26_run0Rows.map Grid.ofRows
theorem box18909_13_gram26_run0_eq : (box18909_13_gram25_left.bind (run row18909Orientation.signs 7 0x9175759191759062759191759253)) = box18909_13_gram26_run0 := by decide +kernel

theorem box18909_13_gram26_run : box18909_13_gram25_left.bind (run row18909Orientation.signs 7 0x9175759191759062759191759253) = box18909_13_gram26_run0 :=
  box18909_13_gram26_run0_eq

def box18909_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram26_run0 0 0 1 9 (63267211360392) false).map Grid.toRows)
def box18909_13_gram26_left : Option (Grid 12) := box18909_13_gram26_leftRows.map Grid.ofRows
theorem box18909_13_gram26_left_eq : splitChild? row18909Orientation.signs box18909_13_gram26_run0 0 0 1 9 (63267211360392) false = box18909_13_gram26_left := by decide +kernel

def box18909_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram26_run0 0 0 1 9 (63267211360392) true).map Grid.toRows)
def box18909_13_gram26_right : Option (Grid 12) := box18909_13_gram26_rightRows.map Grid.ofRows
theorem box18909_13_gram26_right_eq : splitChild? row18909Orientation.signs box18909_13_gram26_run0 0 0 1 9 (63267211360392) true = box18909_13_gram26_right := by decide +kernel

def box18909_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram26_left.bind (run row18909Orientation.signs 9 0x937521535391321093752153539193757591))).map Grid.toRows)
def box18909_13_gram27_run0 : Option (Grid 12) := box18909_13_gram27_run0Rows.map Grid.ofRows
theorem box18909_13_gram27_run0_eq : (box18909_13_gram26_left.bind (run row18909Orientation.signs 9 0x937521535391321093752153539193757591)) = box18909_13_gram27_run0 := by decide +kernel

theorem box18909_13_gram27_run : box18909_13_gram26_left.bind (run row18909Orientation.signs 9 0x937521535391321093752153539193757591) = box18909_13_gram27_run0 :=
  box18909_13_gram27_run0_eq

def box18909_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram27_run0 0 0 5 9 (-32725048048784) false).map Grid.toRows)
def box18909_13_gram27_left : Option (Grid 12) := box18909_13_gram27_leftRows.map Grid.ofRows
theorem box18909_13_gram27_left_eq : splitChild? row18909Orientation.signs box18909_13_gram27_run0 0 0 5 9 (-32725048048784) false = box18909_13_gram27_left := by decide +kernel

def box18909_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram27_run0 0 0 5 9 (-32725048048784) true).map Grid.toRows)
def box18909_13_gram27_right : Option (Grid 12) := box18909_13_gram27_rightRows.map Grid.ofRows
theorem box18909_13_gram27_right_eq : splitChild? row18909Orientation.signs box18909_13_gram27_run0 0 0 5 9 (-32725048048784) true = box18909_13_gram27_right := by decide +kernel

theorem box18909_13_gram55_run : box18909_13_gram25_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram25_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram25_right

def box18909_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram25_right 0 0 1 9 (85607668196027) false).map Grid.toRows)
def box18909_13_gram55_left : Option (Grid 12) := box18909_13_gram55_leftRows.map Grid.ofRows
theorem box18909_13_gram55_left_eq : splitChild? row18909Orientation.signs box18909_13_gram25_right 0 0 1 9 (85607668196027) false = box18909_13_gram55_left := by decide +kernel

def box18909_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram25_right 0 0 1 9 (85607668196027) true).map Grid.toRows)
def box18909_13_gram55_right : Option (Grid 12) := box18909_13_gram55_rightRows.map Grid.ofRows
theorem box18909_13_gram55_right_eq : splitChild? row18909Orientation.signs box18909_13_gram25_right 0 0 1 9 (85607668196027) true = box18909_13_gram55_right := by decide +kernel

theorem box18909_13_gram56_run : box18909_13_gram55_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram55_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram55_left

def box18909_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram55_left 0 0 3 9 (-64713877335184) false).map Grid.toRows)
def box18909_13_gram56_left : Option (Grid 12) := box18909_13_gram56_leftRows.map Grid.ofRows
theorem box18909_13_gram56_left_eq : splitChild? row18909Orientation.signs box18909_13_gram55_left 0 0 3 9 (-64713877335184) false = box18909_13_gram56_left := by decide +kernel

def box18909_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram55_left 0 0 3 9 (-64713877335184) true).map Grid.toRows)
def box18909_13_gram56_right : Option (Grid 12) := box18909_13_gram56_rightRows.map Grid.ofRows
theorem box18909_13_gram56_right_eq : splitChild? row18909Orientation.signs box18909_13_gram55_left 0 0 3 9 (-64713877335184) true = box18909_13_gram56_right := by decide +kernel

def box18909_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram56_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_13_gram57_run0 : Option (Grid 12) := box18909_13_gram57_run0Rows.map Grid.ofRows
theorem box18909_13_gram57_run0_eq : (box18909_13_gram56_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_13_gram57_run0 := by decide +kernel

theorem box18909_13_gram57_run : box18909_13_gram56_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_13_gram57_run0 :=
  box18909_13_gram57_run0_eq

def box18909_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram57_run0 0 0 5 9 (35555791553340) false).map Grid.toRows)
def box18909_13_gram57_left : Option (Grid 12) := box18909_13_gram57_leftRows.map Grid.ofRows
theorem box18909_13_gram57_left_eq : splitChild? row18909Orientation.signs box18909_13_gram57_run0 0 0 5 9 (35555791553340) false = box18909_13_gram57_left := by decide +kernel

def box18909_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram57_run0 0 0 5 9 (35555791553340) true).map Grid.toRows)
def box18909_13_gram57_right : Option (Grid 12) := box18909_13_gram57_rightRows.map Grid.ofRows
theorem box18909_13_gram57_right_eq : splitChild? row18909Orientation.signs box18909_13_gram57_run0 0 0 5 9 (35555791553340) true = box18909_13_gram57_right := by decide +kernel

theorem box18909_13_gram102_run : box18909_13_gram56_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram56_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram56_right

def box18909_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram56_right 0 0 5 9 (35555791553340) false).map Grid.toRows)
def box18909_13_gram102_left : Option (Grid 12) := box18909_13_gram102_leftRows.map Grid.ofRows
theorem box18909_13_gram102_left_eq : splitChild? row18909Orientation.signs box18909_13_gram56_right 0 0 5 9 (35555791553340) false = box18909_13_gram102_left := by decide +kernel

def box18909_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram56_right 0 0 5 9 (35555791553340) true).map Grid.toRows)
def box18909_13_gram102_right : Option (Grid 12) := box18909_13_gram102_rightRows.map Grid.ofRows
theorem box18909_13_gram102_right_eq : splitChild? row18909Orientation.signs box18909_13_gram56_right 0 0 5 9 (35555791553340) true = box18909_13_gram102_right := by decide +kernel

def box18909_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram0_right.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_13_gram162_run0 : Option (Grid 12) := box18909_13_gram162_run0Rows.map Grid.ofRows
theorem box18909_13_gram162_run0_eq : (box18909_13_gram0_right.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210)) = box18909_13_gram162_run0 := by decide +kernel

theorem box18909_13_gram162_run : box18909_13_gram0_right.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210) = box18909_13_gram162_run0 :=
  box18909_13_gram162_run0_eq

def box18909_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram162_run0 0 0 3 9 (-118321138968951) false).map Grid.toRows)
def box18909_13_gram162_left : Option (Grid 12) := box18909_13_gram162_leftRows.map Grid.ofRows
theorem box18909_13_gram162_left_eq : splitChild? row18909Orientation.signs box18909_13_gram162_run0 0 0 3 9 (-118321138968951) false = box18909_13_gram162_left := by decide +kernel

def box18909_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram162_run0 0 0 3 9 (-118321138968951) true).map Grid.toRows)
def box18909_13_gram162_right : Option (Grid 12) := box18909_13_gram162_rightRows.map Grid.ofRows
theorem box18909_13_gram162_right_eq : splitChild? row18909Orientation.signs box18909_13_gram162_run0 0 0 3 9 (-118321138968951) true = box18909_13_gram162_right := by decide +kernel

theorem box18909_13_gram190_run : box18909_13_gram162_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram162_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram162_right

def box18909_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram162_right 0 0 5 9 (132569384613617) false).map Grid.toRows)
def box18909_13_gram190_left : Option (Grid 12) := box18909_13_gram190_leftRows.map Grid.ofRows
theorem box18909_13_gram190_left_eq : splitChild? row18909Orientation.signs box18909_13_gram162_right 0 0 5 9 (132569384613617) false = box18909_13_gram190_left := by decide +kernel

def box18909_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram162_right 0 0 5 9 (132569384613617) true).map Grid.toRows)
def box18909_13_gram190_right : Option (Grid 12) := box18909_13_gram190_rightRows.map Grid.ofRows
theorem box18909_13_gram190_right_eq : splitChild? row18909Orientation.signs box18909_13_gram162_right 0 0 5 9 (132569384613617) true = box18909_13_gram190_right := by decide +kernel

theorem box18909_13_gram191_run : box18909_13_gram190_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram190_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram190_left

def box18909_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram190_left 0 0 1 9 (85607668196027) false).map Grid.toRows)
def box18909_13_gram191_left : Option (Grid 12) := box18909_13_gram191_leftRows.map Grid.ofRows
theorem box18909_13_gram191_left_eq : splitChild? row18909Orientation.signs box18909_13_gram190_left 0 0 1 9 (85607668196027) false = box18909_13_gram191_left := by decide +kernel

def box18909_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram190_left 0 0 1 9 (85607668196027) true).map Grid.toRows)
def box18909_13_gram191_right : Option (Grid 12) := box18909_13_gram191_rightRows.map Grid.ofRows
theorem box18909_13_gram191_right_eq : splitChild? row18909Orientation.signs box18909_13_gram190_left 0 0 1 9 (85607668196027) true = box18909_13_gram191_right := by decide +kernel

theorem box18909_13_gram192_run : box18909_13_gram191_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram191_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram191_left

def box18909_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram191_left 0 0 3 9 (-73001715535640) false).map Grid.toRows)
def box18909_13_gram192_left : Option (Grid 12) := box18909_13_gram192_leftRows.map Grid.ofRows
theorem box18909_13_gram192_left_eq : splitChild? row18909Orientation.signs box18909_13_gram191_left 0 0 3 9 (-73001715535640) false = box18909_13_gram192_left := by decide +kernel

def box18909_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram191_left 0 0 3 9 (-73001715535640) true).map Grid.toRows)
def box18909_13_gram192_right : Option (Grid 12) := box18909_13_gram192_rightRows.map Grid.ofRows
theorem box18909_13_gram192_right_eq : splitChild? row18909Orientation.signs box18909_13_gram191_left 0 0 3 9 (-73001715535640) true = box18909_13_gram192_right := by decide +kernel

theorem box18909_13_gram193_run : box18909_13_gram192_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram192_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram192_left

def box18909_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram192_left 0 0 5 9 (101132797984009) false).map Grid.toRows)
def box18909_13_gram193_left : Option (Grid 12) := box18909_13_gram193_leftRows.map Grid.ofRows
theorem box18909_13_gram193_left_eq : splitChild? row18909Orientation.signs box18909_13_gram192_left 0 0 5 9 (101132797984009) false = box18909_13_gram193_left := by decide +kernel

def box18909_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram192_left 0 0 5 9 (101132797984009) true).map Grid.toRows)
def box18909_13_gram193_right : Option (Grid 12) := box18909_13_gram193_rightRows.map Grid.ofRows
theorem box18909_13_gram193_right_eq : splitChild? row18909Orientation.signs box18909_13_gram192_left 0 0 5 9 (101132797984009) true = box18909_13_gram193_right := by decide +kernel

def box18909_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram193_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_13_gram194_run0 : Option (Grid 12) := box18909_13_gram194_run0Rows.map Grid.ofRows
theorem box18909_13_gram194_run0_eq : (box18909_13_gram193_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_13_gram194_run0 := by decide +kernel

theorem box18909_13_gram194_run : box18909_13_gram193_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_13_gram194_run0 :=
  box18909_13_gram194_run0_eq

def box18909_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram194_run0 0 0 1 9 (56644980149177) false).map Grid.toRows)
def box18909_13_gram194_left : Option (Grid 12) := box18909_13_gram194_leftRows.map Grid.ofRows
theorem box18909_13_gram194_left_eq : splitChild? row18909Orientation.signs box18909_13_gram194_run0 0 0 1 9 (56644980149177) false = box18909_13_gram194_left := by decide +kernel

def box18909_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram194_run0 0 0 1 9 (56644980149177) true).map Grid.toRows)
def box18909_13_gram194_right : Option (Grid 12) := box18909_13_gram194_rightRows.map Grid.ofRows
theorem box18909_13_gram194_right_eq : splitChild? row18909Orientation.signs box18909_13_gram194_run0 0 0 1 9 (56644980149177) true = box18909_13_gram194_right := by decide +kernel

theorem box18909_13_gram223_run : box18909_13_gram193_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram193_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram193_right

def box18909_13_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram193_right 0 0 1 9 (56644980149177) false).map Grid.toRows)
def box18909_13_gram223_left : Option (Grid 12) := box18909_13_gram223_leftRows.map Grid.ofRows
theorem box18909_13_gram223_left_eq : splitChild? row18909Orientation.signs box18909_13_gram193_right 0 0 1 9 (56644980149177) false = box18909_13_gram223_left := by decide +kernel

def box18909_13_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram193_right 0 0 1 9 (56644980149177) true).map Grid.toRows)
def box18909_13_gram223_right : Option (Grid 12) := box18909_13_gram223_rightRows.map Grid.ofRows
theorem box18909_13_gram223_right_eq : splitChild? row18909Orientation.signs box18909_13_gram193_right 0 0 1 9 (56644980149177) true = box18909_13_gram223_right := by decide +kernel

def box18909_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram191_right.bind (run row18909Orientation.signs 7 0x917474919174749142519174a971))).map Grid.toRows)
def box18909_13_gram263_run0 : Option (Grid 12) := box18909_13_gram263_run0Rows.map Grid.ofRows
theorem box18909_13_gram263_run0_eq : (box18909_13_gram191_right.bind (run row18909Orientation.signs 7 0x917474919174749142519174a971)) = box18909_13_gram263_run0 := by decide +kernel

theorem box18909_13_gram263_run : box18909_13_gram191_right.bind (run row18909Orientation.signs 7 0x917474919174749142519174a971) = box18909_13_gram263_run0 :=
  box18909_13_gram263_run0_eq

def box18909_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
def box18909_13_gram263_left : Option (Grid 12) := box18909_13_gram263_leftRows.map Grid.ofRows
theorem box18909_13_gram263_left_eq : splitChild? row18909Orientation.signs box18909_13_gram263_run0 0 0 3 9 (-73001715535640) false = box18909_13_gram263_left := by decide +kernel

def box18909_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
def box18909_13_gram263_right : Option (Grid 12) := box18909_13_gram263_rightRows.map Grid.ofRows
theorem box18909_13_gram263_right_eq : splitChild? row18909Orientation.signs box18909_13_gram263_run0 0 0 3 9 (-73001715535640) true = box18909_13_gram263_right := by decide +kernel

theorem box18909_13_gram283_run : box18909_13_gram263_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram263_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram263_right

def box18909_13_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_right 0 0 5 9 (101132797984009) false).map Grid.toRows)
def box18909_13_gram283_left : Option (Grid 12) := box18909_13_gram283_leftRows.map Grid.ofRows
theorem box18909_13_gram283_left_eq : splitChild? row18909Orientation.signs box18909_13_gram263_right 0 0 5 9 (101132797984009) false = box18909_13_gram283_left := by decide +kernel

def box18909_13_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram263_right 0 0 5 9 (101132797984009) true).map Grid.toRows)
def box18909_13_gram283_right : Option (Grid 12) := box18909_13_gram283_rightRows.map Grid.ofRows
theorem box18909_13_gram283_right_eq : splitChild? row18909Orientation.signs box18909_13_gram263_right 0 0 5 9 (101132797984009) true = box18909_13_gram283_right := by decide +kernel

theorem box18909_13_gram301_run : box18909_13_gram283_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram283_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram283_right

def box18909_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram283_right 0 0 1 9 (111735222669427) false).map Grid.toRows)
def box18909_13_gram301_left : Option (Grid 12) := box18909_13_gram301_leftRows.map Grid.ofRows
theorem box18909_13_gram301_left_eq : splitChild? row18909Orientation.signs box18909_13_gram283_right 0 0 1 9 (111735222669427) false = box18909_13_gram301_left := by decide +kernel

def box18909_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram283_right 0 0 1 9 (111735222669427) true).map Grid.toRows)
def box18909_13_gram301_right : Option (Grid 12) := box18909_13_gram301_rightRows.map Grid.ofRows
theorem box18909_13_gram301_right_eq : splitChild? row18909Orientation.signs box18909_13_gram283_right 0 0 1 9 (111735222669427) true = box18909_13_gram301_right := by decide +kernel

theorem box18909_13_gram326_run : box18909_13_gram190_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram190_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram190_right

def box18909_13_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram190_right 0 0 1 9 (85607668196027) false).map Grid.toRows)
def box18909_13_gram326_left : Option (Grid 12) := box18909_13_gram326_leftRows.map Grid.ofRows
theorem box18909_13_gram326_left_eq : splitChild? row18909Orientation.signs box18909_13_gram190_right 0 0 1 9 (85607668196027) false = box18909_13_gram326_left := by decide +kernel

def box18909_13_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram190_right 0 0 1 9 (85607668196027) true).map Grid.toRows)
def box18909_13_gram326_right : Option (Grid 12) := box18909_13_gram326_rightRows.map Grid.ofRows
theorem box18909_13_gram326_right_eq : splitChild? row18909Orientation.signs box18909_13_gram190_right 0 0 1 9 (85607668196027) true = box18909_13_gram326_right := by decide +kernel

def box18909_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram326_right.bind (run row18909Orientation.signs 8 0x9174749191747491917474919174a971))).map Grid.toRows)
def box18909_13_gram338_run0 : Option (Grid 12) := box18909_13_gram338_run0Rows.map Grid.ofRows
theorem box18909_13_gram338_run0_eq : (box18909_13_gram326_right.bind (run row18909Orientation.signs 8 0x9174749191747491917474919174a971)) = box18909_13_gram338_run0 := by decide +kernel

theorem box18909_13_gram338_run : box18909_13_gram326_right.bind (run row18909Orientation.signs 8 0x9174749191747491917474919174a971) = box18909_13_gram338_run0 :=
  box18909_13_gram338_run0_eq

def box18909_13_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram338_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
def box18909_13_gram338_left : Option (Grid 12) := box18909_13_gram338_leftRows.map Grid.ofRows
theorem box18909_13_gram338_left_eq : splitChild? row18909Orientation.signs box18909_13_gram338_run0 0 0 3 9 (-73001715535640) false = box18909_13_gram338_left := by decide +kernel

def box18909_13_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram338_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
def box18909_13_gram338_right : Option (Grid 12) := box18909_13_gram338_rightRows.map Grid.ofRows
theorem box18909_13_gram338_right_eq : splitChild? row18909Orientation.signs box18909_13_gram338_run0 0 0 3 9 (-73001715535640) true = box18909_13_gram338_right := by decide +kernel

def box18909_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram338_right.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
def box18909_13_gram352_run0 : Option (Grid 12) := box18909_13_gram352_run0Rows.map Grid.ofRows
theorem box18909_13_gram352_run0_eq : (box18909_13_gram338_right.bind (run row18909Orientation.signs 1 0x9532)) = box18909_13_gram352_run0 := by decide +kernel

theorem box18909_13_gram352_run : box18909_13_gram338_right.bind (run row18909Orientation.signs 1 0x9532) = box18909_13_gram352_run0 :=
  box18909_13_gram352_run0_eq

def box18909_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram352_run0 0 0 5 9 (161269015072312) false).map Grid.toRows)
def box18909_13_gram352_left : Option (Grid 12) := box18909_13_gram352_leftRows.map Grid.ofRows
theorem box18909_13_gram352_left_eq : splitChild? row18909Orientation.signs box18909_13_gram352_run0 0 0 5 9 (161269015072312) false = box18909_13_gram352_left := by decide +kernel

def box18909_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram352_run0 0 0 5 9 (161269015072312) true).map Grid.toRows)
def box18909_13_gram352_right : Option (Grid 12) := box18909_13_gram352_rightRows.map Grid.ofRows
theorem box18909_13_gram352_right_eq : splitChild? row18909Orientation.signs box18909_13_gram352_run0 0 0 5 9 (161269015072312) true = box18909_13_gram352_right := by decide +kernel

def box18909_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram352_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
def box18909_13_gram353_run0 : Option (Grid 12) := box18909_13_gram353_run0Rows.map Grid.ofRows
theorem box18909_13_gram353_run0_eq : (box18909_13_gram352_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_13_gram353_run0 := by decide +kernel

theorem box18909_13_gram353_run : box18909_13_gram352_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_13_gram353_run0 :=
  box18909_13_gram353_run0_eq

def box18909_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram353_run0 0 0 1 9 (111735222669427) false).map Grid.toRows)
def box18909_13_gram353_left : Option (Grid 12) := box18909_13_gram353_leftRows.map Grid.ofRows
theorem box18909_13_gram353_left_eq : splitChild? row18909Orientation.signs box18909_13_gram353_run0 0 0 1 9 (111735222669427) false = box18909_13_gram353_left := by decide +kernel

def box18909_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram353_run0 0 0 1 9 (111735222669427) true).map Grid.toRows)
def box18909_13_gram353_right : Option (Grid 12) := box18909_13_gram353_rightRows.map Grid.ofRows
theorem box18909_13_gram353_right_eq : splitChild? row18909Orientation.signs box18909_13_gram353_run0 0 0 1 9 (111735222669427) true = box18909_13_gram353_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
