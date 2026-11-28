module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box23830_12_start : Option (Grid 12) := box23830_12_startRows.map Grid.ofRows
theorem box23830_12_start_eq : (some (angleStart row23830Pattern row23830Cuts (208221114021707, 208590549928640))) = box23830_12_start := by decide +kernel

def box23830_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343912130321061942153))).map Grid.toRows)
def box23830_12_gram0_run0 : Option (Grid 12) := box23830_12_gram0_run0Rows.map Grid.ofRows
theorem box23830_12_gram0_run0_eq : (box23830_12_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343912130321061942153)) = box23830_12_gram0_run0 := by decide +kernel

theorem box23830_12_gram0_run : box23830_12_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343912130321061942153) = box23830_12_gram0_run0 :=
  box23830_12_gram0_run0_eq

def box23830_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram0_run0 0 0 1 11 (113718984572452) false).map Grid.toRows)
def box23830_12_gram0_left : Option (Grid 12) := box23830_12_gram0_leftRows.map Grid.ofRows
theorem box23830_12_gram0_left_eq : splitChild? row23830Orientation.signs box23830_12_gram0_run0 0 0 1 11 (113718984572452) false = box23830_12_gram0_left := by decide +kernel

def box23830_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram0_run0 0 0 1 11 (113718984572452) true).map Grid.toRows)
def box23830_12_gram0_right : Option (Grid 12) := box23830_12_gram0_rightRows.map Grid.ofRows
theorem box23830_12_gram0_right_eq : splitChild? row23830Orientation.signs box23830_12_gram0_run0 0 0 1 11 (113718984572452) true = box23830_12_gram0_right := by decide +kernel

def box23830_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram0_left.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box23830_12_gram1_run0 : Option (Grid 12) := box23830_12_gram1_run0Rows.map Grid.ofRows
theorem box23830_12_gram1_run0_eq : (box23830_12_gram0_left.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box23830_12_gram1_run0 := by decide +kernel

theorem box23830_12_gram1_run : box23830_12_gram0_left.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153) = box23830_12_gram1_run0 :=
  box23830_12_gram1_run0_eq

def box23830_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram1_run0 0 0 1 11 (70153573028455) false).map Grid.toRows)
def box23830_12_gram1_left : Option (Grid 12) := box23830_12_gram1_leftRows.map Grid.ofRows
theorem box23830_12_gram1_left_eq : splitChild? row23830Orientation.signs box23830_12_gram1_run0 0 0 1 11 (70153573028455) false = box23830_12_gram1_left := by decide +kernel

def box23830_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram1_run0 0 0 1 11 (70153573028455) true).map Grid.toRows)
def box23830_12_gram1_right : Option (Grid 12) := box23830_12_gram1_rightRows.map Grid.ofRows
theorem box23830_12_gram1_right_eq : splitChild? row23830Orientation.signs box23830_12_gram1_run0 0 0 1 11 (70153573028455) true = box23830_12_gram1_right := by decide +kernel

theorem box23830_12_gram3_run : box23830_12_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram1_right

def box23830_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram1_right 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box23830_12_gram3_left : Option (Grid 12) := box23830_12_gram3_leftRows.map Grid.ofRows
theorem box23830_12_gram3_left_eq : splitChild? row23830Orientation.signs box23830_12_gram1_right 0 0 0 5 (165627414455267) false = box23830_12_gram3_left := by decide +kernel

def box23830_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram1_right 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box23830_12_gram3_right : Option (Grid 12) := box23830_12_gram3_rightRows.map Grid.ofRows
theorem box23830_12_gram3_right_eq : splitChild? row23830Orientation.signs box23830_12_gram1_right 0 0 0 5 (165627414455267) true = box23830_12_gram3_right := by decide +kernel

theorem box23830_12_gram5_run : box23830_12_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram3_right

def box23830_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram3_right 0 0 1 11 (91936278800453) false).map Grid.toRows)
def box23830_12_gram5_left : Option (Grid 12) := box23830_12_gram5_leftRows.map Grid.ofRows
theorem box23830_12_gram5_left_eq : splitChild? row23830Orientation.signs box23830_12_gram3_right 0 0 1 11 (91936278800453) false = box23830_12_gram5_left := by decide +kernel

def box23830_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram3_right 0 0 1 11 (91936278800453) true).map Grid.toRows)
def box23830_12_gram5_right : Option (Grid 12) := box23830_12_gram5_rightRows.map Grid.ofRows
theorem box23830_12_gram5_right_eq : splitChild? row23830Orientation.signs box23830_12_gram3_right 0 0 1 11 (91936278800453) true = box23830_12_gram5_right := by decide +kernel

theorem box23830_12_gram6_run : box23830_12_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram5_left

def box23830_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram5_left 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box23830_12_gram6_left : Option (Grid 12) := box23830_12_gram6_leftRows.map Grid.ofRows
theorem box23830_12_gram6_left_eq : splitChild? row23830Orientation.signs box23830_12_gram5_left 0 0 0 5 (187108982191953) false = box23830_12_gram6_left := by decide +kernel

def box23830_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram5_left 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box23830_12_gram6_right : Option (Grid 12) := box23830_12_gram6_rightRows.map Grid.ofRows
theorem box23830_12_gram6_right_eq : splitChild? row23830Orientation.signs box23830_12_gram5_left 0 0 0 5 (187108982191953) true = box23830_12_gram6_right := by decide +kernel

def box23830_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram6_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23830_12_gram20_run0 : Option (Grid 12) := box23830_12_gram20_run0Rows.map Grid.ofRows
theorem box23830_12_gram20_run0_eq : (box23830_12_gram6_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_12_gram20_run0 := by decide +kernel

theorem box23830_12_gram20_run : box23830_12_gram6_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_12_gram20_run0 :=
  box23830_12_gram20_run0_eq

def box23830_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram20_run0 0 0 1 11 (81044925914454) false).map Grid.toRows)
def box23830_12_gram20_left : Option (Grid 12) := box23830_12_gram20_leftRows.map Grid.ofRows
theorem box23830_12_gram20_left_eq : splitChild? row23830Orientation.signs box23830_12_gram20_run0 0 0 1 11 (81044925914454) false = box23830_12_gram20_left := by decide +kernel

def box23830_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram20_run0 0 0 1 11 (81044925914454) true).map Grid.toRows)
def box23830_12_gram20_right : Option (Grid 12) := box23830_12_gram20_rightRows.map Grid.ofRows
theorem box23830_12_gram20_right_eq : splitChild? row23830Orientation.signs box23830_12_gram20_run0 0 0 1 11 (81044925914454) true = box23830_12_gram20_right := by decide +kernel

theorem box23830_12_gram41_run : box23830_12_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram5_right

def box23830_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram5_right 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box23830_12_gram41_left : Option (Grid 12) := box23830_12_gram41_leftRows.map Grid.ofRows
theorem box23830_12_gram41_left_eq : splitChild? row23830Orientation.signs box23830_12_gram5_right 0 0 0 5 (187108982191953) false = box23830_12_gram41_left := by decide +kernel

def box23830_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram5_right 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box23830_12_gram41_right : Option (Grid 12) := box23830_12_gram41_rightRows.map Grid.ofRows
theorem box23830_12_gram41_right_eq : splitChild? row23830Orientation.signs box23830_12_gram5_right 0 0 0 5 (187108982191953) true = box23830_12_gram41_right := by decide +kernel

def box23830_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram0_right.bind (run row23830Orientation.signs 11 0x502121303210215321303210215321303210215398b1))).map Grid.toRows)
def box23830_12_gram80_run0 : Option (Grid 12) := box23830_12_gram80_run0Rows.map Grid.ofRows
theorem box23830_12_gram80_run0_eq : (box23830_12_gram0_right.bind (run row23830Orientation.signs 11 0x502121303210215321303210215321303210215398b1)) = box23830_12_gram80_run0 := by decide +kernel

theorem box23830_12_gram80_run : box23830_12_gram0_right.bind (run row23830Orientation.signs 11 0x502121303210215321303210215321303210215398b1) = box23830_12_gram80_run0 :=
  box23830_12_gram80_run0_eq

def box23830_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram80_run0 0 0 1 11 (157284396116449) false).map Grid.toRows)
def box23830_12_gram80_left : Option (Grid 12) := box23830_12_gram80_leftRows.map Grid.ofRows
theorem box23830_12_gram80_left_eq : splitChild? row23830Orientation.signs box23830_12_gram80_run0 0 0 1 11 (157284396116449) false = box23830_12_gram80_left := by decide +kernel

def box23830_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram80_run0 0 0 1 11 (157284396116449) true).map Grid.toRows)
def box23830_12_gram80_right : Option (Grid 12) := box23830_12_gram80_rightRows.map Grid.ofRows
theorem box23830_12_gram80_right_eq : splitChild? row23830Orientation.signs box23830_12_gram80_run0 0 0 1 11 (157284396116449) true = box23830_12_gram80_right := by decide +kernel

theorem box23830_12_gram81_run : box23830_12_gram80_left.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram80_left :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram80_left

def box23830_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram80_left 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box23830_12_gram81_left : Option (Grid 12) := box23830_12_gram81_leftRows.map Grid.ofRows
theorem box23830_12_gram81_left_eq : splitChild? row23830Orientation.signs box23830_12_gram80_left 0 0 0 5 (165627414455267) false = box23830_12_gram81_left := by decide +kernel

def box23830_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram80_left 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box23830_12_gram81_right : Option (Grid 12) := box23830_12_gram81_rightRows.map Grid.ofRows
theorem box23830_12_gram81_right_eq : splitChild? row23830Orientation.signs box23830_12_gram80_left 0 0 0 5 (165627414455267) true = box23830_12_gram81_right := by decide +kernel

theorem box23830_12_gram83_run : box23830_12_gram81_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram81_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram81_right

def box23830_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram81_right 0 0 1 11 (135501690344450) false).map Grid.toRows)
def box23830_12_gram83_left : Option (Grid 12) := box23830_12_gram83_leftRows.map Grid.ofRows
theorem box23830_12_gram83_left_eq : splitChild? row23830Orientation.signs box23830_12_gram81_right 0 0 1 11 (135501690344450) false = box23830_12_gram83_left := by decide +kernel

def box23830_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram81_right 0 0 1 11 (135501690344450) true).map Grid.toRows)
def box23830_12_gram83_right : Option (Grid 12) := box23830_12_gram83_rightRows.map Grid.ofRows
theorem box23830_12_gram83_right_eq : splitChild? row23830Orientation.signs box23830_12_gram81_right 0 0 1 11 (135501690344450) true = box23830_12_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
