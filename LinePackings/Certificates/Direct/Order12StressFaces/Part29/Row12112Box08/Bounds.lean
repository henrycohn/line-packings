module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (205265626766245, 205450344719711)))).map Grid.toRows)
def box12112_8_start : Option (Grid 12) := box12112_8_startRows.map Grid.ofRows
theorem box12112_8_start_eq : (some (angleStart row12112Pattern row12112Cuts (205265626766245, 205450344719711))) = box12112_8_start := by decide +kernel

def box12112_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_8_gram0_run0 : Option (Grid 12) := box12112_8_gram0_run0Rows.map Grid.ofRows
theorem box12112_8_gram0_run0_eq : (box12112_8_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_8_gram0_run0 := by decide +kernel

theorem box12112_8_gram0_run : box12112_8_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_8_gram0_run0 :=
  box12112_8_gram0_run0_eq

def box12112_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_run0 0 0 3 6 (12662880274289) false).map Grid.toRows)
def box12112_8_gram0_left : Option (Grid 12) := box12112_8_gram0_leftRows.map Grid.ofRows
theorem box12112_8_gram0_left_eq : splitChild? row12112Orientation.signs box12112_8_gram0_run0 0 0 3 6 (12662880274289) false = box12112_8_gram0_left := by decide +kernel

def box12112_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_run0 0 0 3 6 (12662880274289) true).map Grid.toRows)
def box12112_8_gram0_right : Option (Grid 12) := box12112_8_gram0_rightRows.map Grid.ofRows
theorem box12112_8_gram0_right_eq : splitChild? row12112Orientation.signs box12112_8_gram0_run0 0 0 3 6 (12662880274289) true = box12112_8_gram0_right := by decide +kernel

theorem box12112_8_gram1_run : box12112_8_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram0_left

def box12112_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_left 0 0 3 6 (-83730851948422) false).map Grid.toRows)
def box12112_8_gram1_left : Option (Grid 12) := box12112_8_gram1_leftRows.map Grid.ofRows
theorem box12112_8_gram1_left_eq : splitChild? row12112Orientation.signs box12112_8_gram0_left 0 0 3 6 (-83730851948422) false = box12112_8_gram1_left := by decide +kernel

def box12112_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_left 0 0 3 6 (-83730851948422) true).map Grid.toRows)
def box12112_8_gram1_right : Option (Grid 12) := box12112_8_gram1_rightRows.map Grid.ofRows
theorem box12112_8_gram1_right_eq : splitChild? row12112Orientation.signs box12112_8_gram0_left 0 0 3 6 (-83730851948422) true = box12112_8_gram1_right := by decide +kernel

theorem box12112_8_gram55_run : box12112_8_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram1_right

def box12112_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram1_right 0 0 2 8 (-111677642323811) false).map Grid.toRows)
def box12112_8_gram55_left : Option (Grid 12) := box12112_8_gram55_leftRows.map Grid.ofRows
theorem box12112_8_gram55_left_eq : splitChild? row12112Orientation.signs box12112_8_gram1_right 0 0 2 8 (-111677642323811) false = box12112_8_gram55_left := by decide +kernel

def box12112_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram1_right 0 0 2 8 (-111677642323811) true).map Grid.toRows)
def box12112_8_gram55_right : Option (Grid 12) := box12112_8_gram55_rightRows.map Grid.ofRows
theorem box12112_8_gram55_right_eq : splitChild? row12112Orientation.signs box12112_8_gram1_right 0 0 2 8 (-111677642323811) true = box12112_8_gram55_right := by decide +kernel

def box12112_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram55_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_8_gram56_run0 : Option (Grid 12) := box12112_8_gram56_run0Rows.map Grid.ofRows
theorem box12112_8_gram56_run0_eq : (box12112_8_gram55_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_8_gram56_run0 := by decide +kernel

theorem box12112_8_gram56_run : box12112_8_gram55_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_8_gram56_run0 :=
  box12112_8_gram56_run0_eq

def box12112_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram56_run0 0 0 2 3 (77554305579231) false).map Grid.toRows)
def box12112_8_gram56_left : Option (Grid 12) := box12112_8_gram56_leftRows.map Grid.ofRows
theorem box12112_8_gram56_left_eq : splitChild? row12112Orientation.signs box12112_8_gram56_run0 0 0 2 3 (77554305579231) false = box12112_8_gram56_left := by decide +kernel

def box12112_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram56_run0 0 0 2 3 (77554305579231) true).map Grid.toRows)
def box12112_8_gram56_right : Option (Grid 12) := box12112_8_gram56_rightRows.map Grid.ofRows
theorem box12112_8_gram56_right_eq : splitChild? row12112Orientation.signs box12112_8_gram56_run0 0 0 2 3 (77554305579231) true = box12112_8_gram56_right := by decide +kernel

def box12112_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_8_gram57_run0 : Option (Grid 12) := box12112_8_gram57_run0Rows.map Grid.ofRows
theorem box12112_8_gram57_run0_eq : (box12112_8_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_8_gram57_run0 := by decide +kernel

theorem box12112_8_gram57_run : box12112_8_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_8_gram57_run0 :=
  box12112_8_gram57_run0_eq

def box12112_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram57_run0 0 0 3 6 (-35533985837067) false).map Grid.toRows)
def box12112_8_gram57_left : Option (Grid 12) := box12112_8_gram57_leftRows.map Grid.ofRows
theorem box12112_8_gram57_left_eq : splitChild? row12112Orientation.signs box12112_8_gram57_run0 0 0 3 6 (-35533985837067) false = box12112_8_gram57_left := by decide +kernel

def box12112_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram57_run0 0 0 3 6 (-35533985837067) true).map Grid.toRows)
def box12112_8_gram57_right : Option (Grid 12) := box12112_8_gram57_rightRows.map Grid.ofRows
theorem box12112_8_gram57_right_eq : splitChild? row12112Orientation.signs box12112_8_gram57_run0 0 0 3 6 (-35533985837067) true = box12112_8_gram57_right := by decide +kernel

def box12112_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_8_gram113_run0 : Option (Grid 12) := box12112_8_gram113_run0Rows.map Grid.ofRows
theorem box12112_8_gram113_run0_eq : (box12112_8_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_8_gram113_run0 := by decide +kernel

theorem box12112_8_gram113_run : box12112_8_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_8_gram113_run0 :=
  box12112_8_gram113_run0_eq

def box12112_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_run0 0 0 2 8 (-158563993521761) false).map Grid.toRows)
def box12112_8_gram113_left : Option (Grid 12) := box12112_8_gram113_leftRows.map Grid.ofRows
theorem box12112_8_gram113_left_eq : splitChild? row12112Orientation.signs box12112_8_gram113_run0 0 0 2 8 (-158563993521761) false = box12112_8_gram113_left := by decide +kernel

def box12112_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_run0 0 0 2 8 (-158563993521761) true).map Grid.toRows)
def box12112_8_gram113_right : Option (Grid 12) := box12112_8_gram113_rightRows.map Grid.ofRows
theorem box12112_8_gram113_right_eq : splitChild? row12112Orientation.signs box12112_8_gram113_run0 0 0 2 8 (-158563993521761) true = box12112_8_gram113_right := by decide +kernel

theorem box12112_8_gram149_run : box12112_8_gram113_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram113_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram113_right

def box12112_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_right 0 0 2 3 (47729622753570) false).map Grid.toRows)
def box12112_8_gram149_left : Option (Grid 12) := box12112_8_gram149_leftRows.map Grid.ofRows
theorem box12112_8_gram149_left_eq : splitChild? row12112Orientation.signs box12112_8_gram113_right 0 0 2 3 (47729622753570) false = box12112_8_gram149_left := by decide +kernel

def box12112_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_right 0 0 2 3 (47729622753570) true).map Grid.toRows)
def box12112_8_gram149_right : Option (Grid 12) := box12112_8_gram149_rightRows.map Grid.ofRows
theorem box12112_8_gram149_right_eq : splitChild? row12112Orientation.signs box12112_8_gram113_right 0 0 2 3 (47729622753570) true = box12112_8_gram149_right := by decide +kernel

theorem box12112_8_gram207_run : box12112_8_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram55_right

def box12112_8_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram55_right 0 0 2 3 (83864767450234) false).map Grid.toRows)
def box12112_8_gram207_left : Option (Grid 12) := box12112_8_gram207_leftRows.map Grid.ofRows
theorem box12112_8_gram207_left_eq : splitChild? row12112Orientation.signs box12112_8_gram55_right 0 0 2 3 (83864767450234) false = box12112_8_gram207_left := by decide +kernel

def box12112_8_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram55_right 0 0 2 3 (83864767450234) true).map Grid.toRows)
def box12112_8_gram207_right : Option (Grid 12) := box12112_8_gram207_rightRows.map Grid.ofRows
theorem box12112_8_gram207_right_eq : splitChild? row12112Orientation.signs box12112_8_gram55_right 0 0 2 3 (83864767450234) true = box12112_8_gram207_right := by decide +kernel

def box12112_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram207_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_8_gram208_run0 : Option (Grid 12) := box12112_8_gram208_run0Rows.map Grid.ofRows
theorem box12112_8_gram208_run0_eq : (box12112_8_gram207_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_8_gram208_run0 := by decide +kernel

theorem box12112_8_gram208_run : box12112_8_gram207_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_8_gram208_run0 :=
  box12112_8_gram208_run0_eq

def box12112_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram208_run0 0 0 3 6 (-35533985837067) false).map Grid.toRows)
def box12112_8_gram208_left : Option (Grid 12) := box12112_8_gram208_leftRows.map Grid.ofRows
theorem box12112_8_gram208_left_eq : splitChild? row12112Orientation.signs box12112_8_gram208_run0 0 0 3 6 (-35533985837067) false = box12112_8_gram208_left := by decide +kernel

def box12112_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram208_run0 0 0 3 6 (-35533985837067) true).map Grid.toRows)
def box12112_8_gram208_right : Option (Grid 12) := box12112_8_gram208_rightRows.map Grid.ofRows
theorem box12112_8_gram208_right_eq : splitChild? row12112Orientation.signs box12112_8_gram208_run0 0 0 3 6 (-35533985837067) true = box12112_8_gram208_right := by decide +kernel

theorem box12112_8_gram322_run : box12112_8_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram0_right

def box12112_8_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_right 0 0 3 6 (109056612497000) false).map Grid.toRows)
def box12112_8_gram322_left : Option (Grid 12) := box12112_8_gram322_leftRows.map Grid.ofRows
theorem box12112_8_gram322_left_eq : splitChild? row12112Orientation.signs box12112_8_gram0_right 0 0 3 6 (109056612497000) false = box12112_8_gram322_left := by decide +kernel

def box12112_8_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram0_right 0 0 3 6 (109056612497000) true).map Grid.toRows)
def box12112_8_gram322_right : Option (Grid 12) := box12112_8_gram322_rightRows.map Grid.ofRows
theorem box12112_8_gram322_right_eq : splitChild? row12112Orientation.signs box12112_8_gram0_right 0 0 3 6 (109056612497000) true = box12112_8_gram322_right := by decide +kernel

theorem box12112_8_gram323_run : box12112_8_gram322_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram322_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram322_left

def box12112_8_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram322_left 0 0 2 8 (-111677642323811) false).map Grid.toRows)
def box12112_8_gram323_left : Option (Grid 12) := box12112_8_gram323_leftRows.map Grid.ofRows
theorem box12112_8_gram323_left_eq : splitChild? row12112Orientation.signs box12112_8_gram322_left 0 0 2 8 (-111677642323811) false = box12112_8_gram323_left := by decide +kernel

def box12112_8_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram322_left 0 0 2 8 (-111677642323811) true).map Grid.toRows)
def box12112_8_gram323_right : Option (Grid 12) := box12112_8_gram323_rightRows.map Grid.ofRows
theorem box12112_8_gram323_right_eq : splitChild? row12112Orientation.signs box12112_8_gram322_left 0 0 2 8 (-111677642323811) true = box12112_8_gram323_right := by decide +kernel

def box12112_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram323_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_8_gram324_run0 : Option (Grid 12) := box12112_8_gram324_run0Rows.map Grid.ofRows
theorem box12112_8_gram324_run0_eq : (box12112_8_gram323_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_8_gram324_run0 := by decide +kernel

theorem box12112_8_gram324_run : box12112_8_gram323_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_8_gram324_run0 :=
  box12112_8_gram324_run0_eq

def box12112_8_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram324_run0 0 0 2 3 (77554305579231) false).map Grid.toRows)
def box12112_8_gram324_left : Option (Grid 12) := box12112_8_gram324_leftRows.map Grid.ofRows
theorem box12112_8_gram324_left_eq : splitChild? row12112Orientation.signs box12112_8_gram324_run0 0 0 2 3 (77554305579231) false = box12112_8_gram324_left := by decide +kernel

def box12112_8_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram324_run0 0 0 2 3 (77554305579231) true).map Grid.toRows)
def box12112_8_gram324_right : Option (Grid 12) := box12112_8_gram324_rightRows.map Grid.ofRows
theorem box12112_8_gram324_right_eq : splitChild? row12112Orientation.signs box12112_8_gram324_run0 0 0 2 3 (77554305579231) true = box12112_8_gram324_right := by decide +kernel

theorem box12112_8_gram325_run : box12112_8_gram324_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram324_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram324_left

def box12112_8_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram324_left 0 0 3 6 (60859746385644) false).map Grid.toRows)
def box12112_8_gram325_left : Option (Grid 12) := box12112_8_gram325_leftRows.map Grid.ofRows
theorem box12112_8_gram325_left_eq : splitChild? row12112Orientation.signs box12112_8_gram324_left 0 0 3 6 (60859746385644) false = box12112_8_gram325_left := by decide +kernel

def box12112_8_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram324_left 0 0 3 6 (60859746385644) true).map Grid.toRows)
def box12112_8_gram325_right : Option (Grid 12) := box12112_8_gram325_rightRows.map Grid.ofRows
theorem box12112_8_gram325_right_eq : splitChild? row12112Orientation.signs box12112_8_gram324_left 0 0 3 6 (60859746385644) true = box12112_8_gram325_right := by decide +kernel

def box12112_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram325_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_8_gram326_run0 : Option (Grid 12) := box12112_8_gram326_run0Rows.map Grid.ofRows
theorem box12112_8_gram326_run0_eq : (box12112_8_gram325_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_8_gram326_run0 := by decide +kernel

theorem box12112_8_gram326_run : box12112_8_gram325_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_8_gram326_run0 :=
  box12112_8_gram326_run0_eq

def box12112_8_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram326_run0 0 0 2 8 (-158563993521761) false).map Grid.toRows)
def box12112_8_gram326_left : Option (Grid 12) := box12112_8_gram326_leftRows.map Grid.ofRows
theorem box12112_8_gram326_left_eq : splitChild? row12112Orientation.signs box12112_8_gram326_run0 0 0 2 8 (-158563993521761) false = box12112_8_gram326_left := by decide +kernel

def box12112_8_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram326_run0 0 0 2 8 (-158563993521761) true).map Grid.toRows)
def box12112_8_gram326_right : Option (Grid 12) := box12112_8_gram326_rightRows.map Grid.ofRows
theorem box12112_8_gram326_right_eq : splitChild? row12112Orientation.signs box12112_8_gram326_run0 0 0 2 8 (-158563993521761) true = box12112_8_gram326_right := by decide +kernel

theorem box12112_8_gram350_run : box12112_8_gram326_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram326_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram326_right

def box12112_8_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram326_right 0 0 2 3 (47729622753570) false).map Grid.toRows)
def box12112_8_gram350_left : Option (Grid 12) := box12112_8_gram350_leftRows.map Grid.ofRows
theorem box12112_8_gram350_left_eq : splitChild? row12112Orientation.signs box12112_8_gram326_right 0 0 2 3 (47729622753570) false = box12112_8_gram350_left := by decide +kernel

def box12112_8_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram326_right 0 0 2 3 (47729622753570) true).map Grid.toRows)
def box12112_8_gram350_right : Option (Grid 12) := box12112_8_gram350_rightRows.map Grid.ofRows
theorem box12112_8_gram350_right_eq : splitChild? row12112Orientation.signs box12112_8_gram326_right 0 0 2 3 (47729622753570) true = box12112_8_gram350_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
