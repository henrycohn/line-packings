module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_22_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (207851678114774, 208036396068240)))).map Grid.toRows)
def box12112_22_start : Option (Grid 12) := box12112_22_startRows.map Grid.ofRows
theorem box12112_22_start_eq : (some (angleStart row12112Pattern row12112Cuts (207851678114774, 208036396068240))) = box12112_22_start := by decide +kernel

def box12112_22_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_22_gram0_run0 : Option (Grid 12) := box12112_22_gram0_run0Rows.map Grid.ofRows
theorem box12112_22_gram0_run0_eq : (box12112_22_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_22_gram0_run0 := by decide +kernel

theorem box12112_22_gram0_run : box12112_22_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_22_gram0_run0 :=
  box12112_22_gram0_run0_eq

def box12112_22_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_run0 0 0 3 6 (18422846146003) false).map Grid.toRows)
def box12112_22_gram0_left : Option (Grid 12) := box12112_22_gram0_leftRows.map Grid.ofRows
theorem box12112_22_gram0_left_eq : splitChild? row12112Orientation.signs box12112_22_gram0_run0 0 0 3 6 (18422846146003) false = box12112_22_gram0_left := by decide +kernel

def box12112_22_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_run0 0 0 3 6 (18422846146003) true).map Grid.toRows)
def box12112_22_gram0_right : Option (Grid 12) := box12112_22_gram0_rightRows.map Grid.ofRows
theorem box12112_22_gram0_right_eq : splitChild? row12112Orientation.signs box12112_22_gram0_run0 0 0 3 6 (18422846146003) true = box12112_22_gram0_right := by decide +kernel

theorem box12112_22_gram1_run : box12112_22_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram0_left

def box12112_22_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_left 0 0 3 6 (-76383928815116) false).map Grid.toRows)
def box12112_22_gram1_left : Option (Grid 12) := box12112_22_gram1_leftRows.map Grid.ofRows
theorem box12112_22_gram1_left_eq : splitChild? row12112Orientation.signs box12112_22_gram0_left 0 0 3 6 (-76383928815116) false = box12112_22_gram1_left := by decide +kernel

def box12112_22_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_left 0 0 3 6 (-76383928815116) true).map Grid.toRows)
def box12112_22_gram1_right : Option (Grid 12) := box12112_22_gram1_rightRows.map Grid.ofRows
theorem box12112_22_gram1_right_eq : splitChild? row12112Orientation.signs box12112_22_gram0_left 0 0 3 6 (-76383928815116) true = box12112_22_gram1_right := by decide +kernel

theorem box12112_22_gram73_run : box12112_22_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram1_right

def box12112_22_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram1_right 0 0 2 8 (-116766183236669) false).map Grid.toRows)
def box12112_22_gram73_left : Option (Grid 12) := box12112_22_gram73_leftRows.map Grid.ofRows
theorem box12112_22_gram73_left_eq : splitChild? row12112Orientation.signs box12112_22_gram1_right 0 0 2 8 (-116766183236669) false = box12112_22_gram73_left := by decide +kernel

def box12112_22_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram1_right 0 0 2 8 (-116766183236669) true).map Grid.toRows)
def box12112_22_gram73_right : Option (Grid 12) := box12112_22_gram73_rightRows.map Grid.ofRows
theorem box12112_22_gram73_right_eq : splitChild? row12112Orientation.signs box12112_22_gram1_right 0 0 2 8 (-116766183236669) true = box12112_22_gram73_right := by decide +kernel

def box12112_22_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram73_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_22_gram74_run0 : Option (Grid 12) := box12112_22_gram74_run0Rows.map Grid.ofRows
theorem box12112_22_gram74_run0_eq : (box12112_22_gram73_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_22_gram74_run0 := by decide +kernel

theorem box12112_22_gram74_run : box12112_22_gram73_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_22_gram74_run0 :=
  box12112_22_gram74_run0_eq

def box12112_22_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram74_run0 0 0 2 3 (77790740132943) false).map Grid.toRows)
def box12112_22_gram74_left : Option (Grid 12) := box12112_22_gram74_leftRows.map Grid.ofRows
theorem box12112_22_gram74_left_eq : splitChild? row12112Orientation.signs box12112_22_gram74_run0 0 0 2 3 (77790740132943) false = box12112_22_gram74_left := by decide +kernel

def box12112_22_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram74_run0 0 0 2 3 (77790740132943) true).map Grid.toRows)
def box12112_22_gram74_right : Option (Grid 12) := box12112_22_gram74_rightRows.map Grid.ofRows
theorem box12112_22_gram74_right_eq : splitChild? row12112Orientation.signs box12112_22_gram74_run0 0 0 2 3 (77790740132943) true = box12112_22_gram74_right := by decide +kernel

def box12112_22_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram74_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_22_gram75_run0 : Option (Grid 12) := box12112_22_gram75_run0Rows.map Grid.ofRows
theorem box12112_22_gram75_run0_eq : (box12112_22_gram74_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_22_gram75_run0 := by decide +kernel

theorem box12112_22_gram75_run : box12112_22_gram74_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_22_gram75_run0 :=
  box12112_22_gram75_run0_eq

def box12112_22_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram75_run0 0 0 3 6 (-28980541334557) false).map Grid.toRows)
def box12112_22_gram75_left : Option (Grid 12) := box12112_22_gram75_leftRows.map Grid.ofRows
theorem box12112_22_gram75_left_eq : splitChild? row12112Orientation.signs box12112_22_gram75_run0 0 0 3 6 (-28980541334557) false = box12112_22_gram75_left := by decide +kernel

def box12112_22_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram75_run0 0 0 3 6 (-28980541334557) true).map Grid.toRows)
def box12112_22_gram75_right : Option (Grid 12) := box12112_22_gram75_rightRows.map Grid.ofRows
theorem box12112_22_gram75_right_eq : splitChild? row12112Orientation.signs box12112_22_gram75_run0 0 0 3 6 (-28980541334557) true = box12112_22_gram75_right := by decide +kernel

theorem box12112_22_gram76_run : box12112_22_gram75_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram75_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram75_left

def box12112_22_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram75_left 0 0 2 8 (-162374942670450) false).map Grid.toRows)
def box12112_22_gram76_left : Option (Grid 12) := box12112_22_gram76_leftRows.map Grid.ofRows
theorem box12112_22_gram76_left_eq : splitChild? row12112Orientation.signs box12112_22_gram75_left 0 0 2 8 (-162374942670450) false = box12112_22_gram76_left := by decide +kernel

def box12112_22_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram75_left 0 0 2 8 (-162374942670450) true).map Grid.toRows)
def box12112_22_gram76_right : Option (Grid 12) := box12112_22_gram76_rightRows.map Grid.ofRows
theorem box12112_22_gram76_right_eq : splitChild? row12112Orientation.signs box12112_22_gram75_left 0 0 2 8 (-162374942670450) true = box12112_22_gram76_right := by decide +kernel

theorem box12112_22_gram90_run : box12112_22_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram76_right

def box12112_22_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram76_right 0 0 2 3 (51643355269020) false).map Grid.toRows)
def box12112_22_gram90_left : Option (Grid 12) := box12112_22_gram90_leftRows.map Grid.ofRows
theorem box12112_22_gram90_left_eq : splitChild? row12112Orientation.signs box12112_22_gram76_right 0 0 2 3 (51643355269020) false = box12112_22_gram90_left := by decide +kernel

def box12112_22_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram76_right 0 0 2 3 (51643355269020) true).map Grid.toRows)
def box12112_22_gram90_right : Option (Grid 12) := box12112_22_gram90_rightRows.map Grid.ofRows
theorem box12112_22_gram90_right_eq : splitChild? row12112Orientation.signs box12112_22_gram76_right 0 0 2 3 (51643355269020) true = box12112_22_gram90_right := by decide +kernel

def box12112_22_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram90_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_22_gram91_run0 : Option (Grid 12) := box12112_22_gram91_run0Rows.map Grid.ofRows
theorem box12112_22_gram91_run0_eq : (box12112_22_gram90_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_22_gram91_run0 := by decide +kernel

theorem box12112_22_gram91_run : box12112_22_gram90_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_22_gram91_run0 :=
  box12112_22_gram91_run0_eq

def box12112_22_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram91_run0 0 0 3 6 (-52682235074837) false).map Grid.toRows)
def box12112_22_gram91_left : Option (Grid 12) := box12112_22_gram91_leftRows.map Grid.ofRows
theorem box12112_22_gram91_left_eq : splitChild? row12112Orientation.signs box12112_22_gram91_run0 0 0 3 6 (-52682235074837) false = box12112_22_gram91_left := by decide +kernel

def box12112_22_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram91_run0 0 0 3 6 (-52682235074837) true).map Grid.toRows)
def box12112_22_gram91_right : Option (Grid 12) := box12112_22_gram91_rightRows.map Grid.ofRows
theorem box12112_22_gram91_right_eq : splitChild? row12112Orientation.signs box12112_22_gram91_run0 0 0 3 6 (-52682235074837) true = box12112_22_gram91_right := by decide +kernel

def box12112_22_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram75_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_22_gram169_run0 : Option (Grid 12) := box12112_22_gram169_run0Rows.map Grid.ofRows
theorem box12112_22_gram169_run0_eq : (box12112_22_gram75_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_22_gram169_run0 := by decide +kernel

theorem box12112_22_gram169_run : box12112_22_gram75_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_22_gram169_run0 :=
  box12112_22_gram169_run0_eq

def box12112_22_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_run0 0 0 2 8 (-162401289652455) false).map Grid.toRows)
def box12112_22_gram169_left : Option (Grid 12) := box12112_22_gram169_leftRows.map Grid.ofRows
theorem box12112_22_gram169_left_eq : splitChild? row12112Orientation.signs box12112_22_gram169_run0 0 0 2 8 (-162401289652455) false = box12112_22_gram169_left := by decide +kernel

def box12112_22_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_run0 0 0 2 8 (-162401289652455) true).map Grid.toRows)
def box12112_22_gram169_right : Option (Grid 12) := box12112_22_gram169_rightRows.map Grid.ofRows
theorem box12112_22_gram169_right_eq : splitChild? row12112Orientation.signs box12112_22_gram169_run0 0 0 2 8 (-162401289652455) true = box12112_22_gram169_right := by decide +kernel

theorem box12112_22_gram170_run : box12112_22_gram169_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram169_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram169_left

def box12112_22_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_left 0 0 3 6 (-5278847594277) false).map Grid.toRows)
def box12112_22_gram170_left : Option (Grid 12) := box12112_22_gram170_leftRows.map Grid.ofRows
theorem box12112_22_gram170_left_eq : splitChild? row12112Orientation.signs box12112_22_gram169_left 0 0 3 6 (-5278847594277) false = box12112_22_gram170_left := by decide +kernel

def box12112_22_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_left 0 0 3 6 (-5278847594277) true).map Grid.toRows)
def box12112_22_gram170_right : Option (Grid 12) := box12112_22_gram170_rightRows.map Grid.ofRows
theorem box12112_22_gram170_right_eq : splitChild? row12112Orientation.signs box12112_22_gram169_left 0 0 3 6 (-5278847594277) true = box12112_22_gram170_right := by decide +kernel

theorem box12112_22_gram217_run : box12112_22_gram169_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram169_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram169_right

def box12112_22_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_right 0 0 2 3 (51643355269020) false).map Grid.toRows)
def box12112_22_gram217_left : Option (Grid 12) := box12112_22_gram217_leftRows.map Grid.ofRows
theorem box12112_22_gram217_left_eq : splitChild? row12112Orientation.signs box12112_22_gram169_right 0 0 2 3 (51643355269020) false = box12112_22_gram217_left := by decide +kernel

def box12112_22_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram169_right 0 0 2 3 (51643355269020) true).map Grid.toRows)
def box12112_22_gram217_right : Option (Grid 12) := box12112_22_gram217_rightRows.map Grid.ofRows
theorem box12112_22_gram217_right_eq : splitChild? row12112Orientation.signs box12112_22_gram169_right 0 0 2 3 (51643355269020) true = box12112_22_gram217_right := by decide +kernel

def box12112_22_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram217_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_22_gram218_run0 : Option (Grid 12) := box12112_22_gram218_run0Rows.map Grid.ofRows
theorem box12112_22_gram218_run0_eq : (box12112_22_gram217_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram218_run0 := by decide +kernel

theorem box12112_22_gram218_run : box12112_22_gram217_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram218_run0 :=
  box12112_22_gram218_run0_eq

def box12112_22_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram218_run0 0 0 3 6 (-5278847594277) false).map Grid.toRows)
def box12112_22_gram218_left : Option (Grid 12) := box12112_22_gram218_leftRows.map Grid.ofRows
theorem box12112_22_gram218_left_eq : splitChild? row12112Orientation.signs box12112_22_gram218_run0 0 0 3 6 (-5278847594277) false = box12112_22_gram218_left := by decide +kernel

def box12112_22_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram218_run0 0 0 3 6 (-5278847594277) true).map Grid.toRows)
def box12112_22_gram218_right : Option (Grid 12) := box12112_22_gram218_rightRows.map Grid.ofRows
theorem box12112_22_gram218_right_eq : splitChild? row12112Orientation.signs box12112_22_gram218_run0 0 0 3 6 (-5278847594277) true = box12112_22_gram218_right := by decide +kernel

def box12112_22_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram218_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_22_gram219_run0 : Option (Grid 12) := box12112_22_gram219_run0Rows.map Grid.ofRows
theorem box12112_22_gram219_run0_eq : (box12112_22_gram218_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_22_gram219_run0 := by decide +kernel

theorem box12112_22_gram219_run : box12112_22_gram218_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_22_gram219_run0 :=
  box12112_22_gram219_run0_eq

def box12112_22_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram219_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
def box12112_22_gram219_left : Option (Grid 12) := box12112_22_gram219_leftRows.map Grid.ofRows
theorem box12112_22_gram219_left_eq : splitChild? row12112Orientation.signs box12112_22_gram219_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram219_left := by decide +kernel

def box12112_22_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram219_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
def box12112_22_gram219_right : Option (Grid 12) := box12112_22_gram219_rightRows.map Grid.ofRows
theorem box12112_22_gram219_right_eq : splitChild? row12112Orientation.signs box12112_22_gram219_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram219_right := by decide +kernel

def box12112_22_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram73_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_22_gram343_run0 : Option (Grid 12) := box12112_22_gram343_run0Rows.map Grid.ofRows
theorem box12112_22_gram343_run0_eq : (box12112_22_gram73_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram343_run0 := by decide +kernel

theorem box12112_22_gram343_run : box12112_22_gram73_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram343_run0 :=
  box12112_22_gram343_run0_eq

def box12112_22_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram343_run0 0 0 2 3 (89558886935940) false).map Grid.toRows)
def box12112_22_gram343_left : Option (Grid 12) := box12112_22_gram343_leftRows.map Grid.ofRows
theorem box12112_22_gram343_left_eq : splitChild? row12112Orientation.signs box12112_22_gram343_run0 0 0 2 3 (89558886935940) false = box12112_22_gram343_left := by decide +kernel

def box12112_22_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram343_run0 0 0 2 3 (89558886935940) true).map Grid.toRows)
def box12112_22_gram343_right : Option (Grid 12) := box12112_22_gram343_rightRows.map Grid.ofRows
theorem box12112_22_gram343_right_eq : splitChild? row12112Orientation.signs box12112_22_gram343_run0 0 0 2 3 (89558886935940) true = box12112_22_gram343_right := by decide +kernel

def box12112_22_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram343_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_22_gram344_run0 : Option (Grid 12) := box12112_22_gram344_run0Rows.map Grid.ofRows
theorem box12112_22_gram344_run0_eq : (box12112_22_gram343_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_22_gram344_run0 := by decide +kernel

theorem box12112_22_gram344_run : box12112_22_gram343_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_22_gram344_run0 :=
  box12112_22_gram344_run0_eq

def box12112_22_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram344_run0 0 0 3 6 (-28980541334557) false).map Grid.toRows)
def box12112_22_gram344_left : Option (Grid 12) := box12112_22_gram344_leftRows.map Grid.ofRows
theorem box12112_22_gram344_left_eq : splitChild? row12112Orientation.signs box12112_22_gram344_run0 0 0 3 6 (-28980541334557) false = box12112_22_gram344_left := by decide +kernel

def box12112_22_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram344_run0 0 0 3 6 (-28980541334557) true).map Grid.toRows)
def box12112_22_gram344_right : Option (Grid 12) := box12112_22_gram344_rightRows.map Grid.ofRows
theorem box12112_22_gram344_right_eq : splitChild? row12112Orientation.signs box12112_22_gram344_run0 0 0 3 6 (-28980541334557) true = box12112_22_gram344_right := by decide +kernel

def box12112_22_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram344_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
def box12112_22_gram345_run0 : Option (Grid 12) := box12112_22_gram345_run0Rows.map Grid.ofRows
theorem box12112_22_gram345_run0_eq : (box12112_22_gram344_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_22_gram345_run0 := by decide +kernel

theorem box12112_22_gram345_run : box12112_22_gram344_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_22_gram345_run0 :=
  box12112_22_gram345_run0_eq

def box12112_22_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram345_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
def box12112_22_gram345_left : Option (Grid 12) := box12112_22_gram345_leftRows.map Grid.ofRows
theorem box12112_22_gram345_left_eq : splitChild? row12112Orientation.signs box12112_22_gram345_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram345_left := by decide +kernel

def box12112_22_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram345_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
def box12112_22_gram345_right : Option (Grid 12) := box12112_22_gram345_rightRows.map Grid.ofRows
theorem box12112_22_gram345_right_eq : splitChild? row12112Orientation.signs box12112_22_gram345_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram345_right := by decide +kernel

theorem box12112_22_gram346_run : box12112_22_gram345_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram345_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram345_left

def box12112_22_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram345_left 0 0 2 3 (57527428670519) false).map Grid.toRows)
def box12112_22_gram346_left : Option (Grid 12) := box12112_22_gram346_leftRows.map Grid.ofRows
theorem box12112_22_gram346_left_eq : splitChild? row12112Orientation.signs box12112_22_gram345_left 0 0 2 3 (57527428670519) false = box12112_22_gram346_left := by decide +kernel

def box12112_22_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram345_left 0 0 2 3 (57527428670519) true).map Grid.toRows)
def box12112_22_gram346_right : Option (Grid 12) := box12112_22_gram346_rightRows.map Grid.ofRows
theorem box12112_22_gram346_right_eq : splitChild? row12112Orientation.signs box12112_22_gram345_left 0 0 2 3 (57527428670519) true = box12112_22_gram346_right := by decide +kernel

def box12112_22_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram344_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_22_gram430_run0 : Option (Grid 12) := box12112_22_gram430_run0Rows.map Grid.ofRows
theorem box12112_22_gram430_run0_eq : (box12112_22_gram344_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_22_gram430_run0 := by decide +kernel

theorem box12112_22_gram430_run : box12112_22_gram344_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_22_gram430_run0 :=
  box12112_22_gram430_run0_eq

def box12112_22_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram430_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
def box12112_22_gram430_left : Option (Grid 12) := box12112_22_gram430_leftRows.map Grid.ofRows
theorem box12112_22_gram430_left_eq : splitChild? row12112Orientation.signs box12112_22_gram430_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram430_left := by decide +kernel

def box12112_22_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram430_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
def box12112_22_gram430_right : Option (Grid 12) := box12112_22_gram430_rightRows.map Grid.ofRows
theorem box12112_22_gram430_right_eq : splitChild? row12112Orientation.signs box12112_22_gram430_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram430_right := by decide +kernel

theorem box12112_22_gram431_run : box12112_22_gram430_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram430_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram430_left

def box12112_22_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram430_left 0 0 2 3 (57527428670519) false).map Grid.toRows)
def box12112_22_gram431_left : Option (Grid 12) := box12112_22_gram431_leftRows.map Grid.ofRows
theorem box12112_22_gram431_left_eq : splitChild? row12112Orientation.signs box12112_22_gram430_left 0 0 2 3 (57527428670519) false = box12112_22_gram431_left := by decide +kernel

def box12112_22_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram430_left 0 0 2 3 (57527428670519) true).map Grid.toRows)
def box12112_22_gram431_right : Option (Grid 12) := box12112_22_gram431_rightRows.map Grid.ofRows
theorem box12112_22_gram431_right_eq : splitChild? row12112Orientation.signs box12112_22_gram430_left 0 0 2 3 (57527428670519) true = box12112_22_gram431_right := by decide +kernel

def box12112_22_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram431_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_22_gram443_run0 : Option (Grid 12) := box12112_22_gram443_run0Rows.map Grid.ofRows
theorem box12112_22_gram443_run0_eq : (box12112_22_gram431_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_22_gram443_run0 := by decide +kernel

theorem box12112_22_gram443_run : box12112_22_gram431_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_22_gram443_run0 :=
  box12112_22_gram443_run0_eq

def box12112_22_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram443_run0 0 0 3 6 (-5278847594277) false).map Grid.toRows)
def box12112_22_gram443_left : Option (Grid 12) := box12112_22_gram443_leftRows.map Grid.ofRows
theorem box12112_22_gram443_left_eq : splitChild? row12112Orientation.signs box12112_22_gram443_run0 0 0 3 6 (-5278847594277) false = box12112_22_gram443_left := by decide +kernel

def box12112_22_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram443_run0 0 0 3 6 (-5278847594277) true).map Grid.toRows)
def box12112_22_gram443_right : Option (Grid 12) := box12112_22_gram443_rightRows.map Grid.ofRows
theorem box12112_22_gram443_right_eq : splitChild? row12112Orientation.signs box12112_22_gram443_run0 0 0 3 6 (-5278847594277) true = box12112_22_gram443_right := by decide +kernel

theorem box12112_22_gram562_run : box12112_22_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram0_right

def box12112_22_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_right 0 0 3 6 (113229621107121) false).map Grid.toRows)
def box12112_22_gram562_left : Option (Grid 12) := box12112_22_gram562_leftRows.map Grid.ofRows
theorem box12112_22_gram562_left_eq : splitChild? row12112Orientation.signs box12112_22_gram0_right 0 0 3 6 (113229621107121) false = box12112_22_gram562_left := by decide +kernel

def box12112_22_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram0_right 0 0 3 6 (113229621107121) true).map Grid.toRows)
def box12112_22_gram562_right : Option (Grid 12) := box12112_22_gram562_rightRows.map Grid.ofRows
theorem box12112_22_gram562_right_eq : splitChild? row12112Orientation.signs box12112_22_gram0_right 0 0 3 6 (113229621107121) true = box12112_22_gram562_right := by decide +kernel

def box12112_22_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram562_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_22_gram563_run0 : Option (Grid 12) := box12112_22_gram563_run0Rows.map Grid.ofRows
theorem box12112_22_gram563_run0_eq : (box12112_22_gram562_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_22_gram563_run0 := by decide +kernel

theorem box12112_22_gram563_run : box12112_22_gram562_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_22_gram563_run0 :=
  box12112_22_gram563_run0_eq

def box12112_22_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram563_run0 0 0 2 8 (-116766183236669) false).map Grid.toRows)
def box12112_22_gram563_left : Option (Grid 12) := box12112_22_gram563_leftRows.map Grid.ofRows
theorem box12112_22_gram563_left_eq : splitChild? row12112Orientation.signs box12112_22_gram563_run0 0 0 2 8 (-116766183236669) false = box12112_22_gram563_left := by decide +kernel

def box12112_22_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram563_run0 0 0 2 8 (-116766183236669) true).map Grid.toRows)
def box12112_22_gram563_right : Option (Grid 12) := box12112_22_gram563_rightRows.map Grid.ofRows
theorem box12112_22_gram563_right_eq : splitChild? row12112Orientation.signs box12112_22_gram563_run0 0 0 2 8 (-116766183236669) true = box12112_22_gram563_right := by decide +kernel

def box12112_22_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram563_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_22_gram564_run0 : Option (Grid 12) := box12112_22_gram564_run0Rows.map Grid.ofRows
theorem box12112_22_gram564_run0_eq : (box12112_22_gram563_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_22_gram564_run0 := by decide +kernel

theorem box12112_22_gram564_run : box12112_22_gram563_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_22_gram564_run0 :=
  box12112_22_gram564_run0_eq

def box12112_22_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram564_run0 0 0 2 3 (77790740132943) false).map Grid.toRows)
def box12112_22_gram564_left : Option (Grid 12) := box12112_22_gram564_leftRows.map Grid.ofRows
theorem box12112_22_gram564_left_eq : splitChild? row12112Orientation.signs box12112_22_gram564_run0 0 0 2 3 (77790740132943) false = box12112_22_gram564_left := by decide +kernel

def box12112_22_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram564_run0 0 0 2 3 (77790740132943) true).map Grid.toRows)
def box12112_22_gram564_right : Option (Grid 12) := box12112_22_gram564_rightRows.map Grid.ofRows
theorem box12112_22_gram564_right_eq : splitChild? row12112Orientation.signs box12112_22_gram564_run0 0 0 2 3 (77790740132943) true = box12112_22_gram564_right := by decide +kernel

theorem box12112_22_gram565_run : box12112_22_gram564_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram564_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram564_left

def box12112_22_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram564_left 0 0 3 6 (65826233626562) false).map Grid.toRows)
def box12112_22_gram565_left : Option (Grid 12) := box12112_22_gram565_leftRows.map Grid.ofRows
theorem box12112_22_gram565_left_eq : splitChild? row12112Orientation.signs box12112_22_gram564_left 0 0 3 6 (65826233626562) false = box12112_22_gram565_left := by decide +kernel

def box12112_22_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram564_left 0 0 3 6 (65826233626562) true).map Grid.toRows)
def box12112_22_gram565_right : Option (Grid 12) := box12112_22_gram565_rightRows.map Grid.ofRows
theorem box12112_22_gram565_right_eq : splitChild? row12112Orientation.signs box12112_22_gram564_left 0 0 3 6 (65826233626562) true = box12112_22_gram565_right := by decide +kernel

def box12112_22_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram565_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_22_gram566_run0 : Option (Grid 12) := box12112_22_gram566_run0Rows.map Grid.ofRows
theorem box12112_22_gram566_run0_eq : (box12112_22_gram565_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_22_gram566_run0 := by decide +kernel

theorem box12112_22_gram566_run : box12112_22_gram565_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_22_gram566_run0 :=
  box12112_22_gram566_run0_eq

def box12112_22_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_run0 0 0 2 8 (-162401289652455) false).map Grid.toRows)
def box12112_22_gram566_left : Option (Grid 12) := box12112_22_gram566_leftRows.map Grid.ofRows
theorem box12112_22_gram566_left_eq : splitChild? row12112Orientation.signs box12112_22_gram566_run0 0 0 2 8 (-162401289652455) false = box12112_22_gram566_left := by decide +kernel

def box12112_22_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_run0 0 0 2 8 (-162401289652455) true).map Grid.toRows)
def box12112_22_gram566_right : Option (Grid 12) := box12112_22_gram566_rightRows.map Grid.ofRows
theorem box12112_22_gram566_right_eq : splitChild? row12112Orientation.signs box12112_22_gram566_run0 0 0 2 8 (-162401289652455) true = box12112_22_gram566_right := by decide +kernel

theorem box12112_22_gram598_run : box12112_22_gram566_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram566_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram566_right

def box12112_22_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_right 0 0 2 3 (51643355269020) false).map Grid.toRows)
def box12112_22_gram598_left : Option (Grid 12) := box12112_22_gram598_leftRows.map Grid.ofRows
theorem box12112_22_gram598_left_eq : splitChild? row12112Orientation.signs box12112_22_gram566_right 0 0 2 3 (51643355269020) false = box12112_22_gram598_left := by decide +kernel

def box12112_22_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_right 0 0 2 3 (51643355269020) true).map Grid.toRows)
def box12112_22_gram598_right : Option (Grid 12) := box12112_22_gram598_rightRows.map Grid.ofRows
theorem box12112_22_gram598_right_eq : splitChild? row12112Orientation.signs box12112_22_gram566_right 0 0 2 3 (51643355269020) true = box12112_22_gram598_right := by decide +kernel

def box12112_22_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram598_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_22_gram599_run0 : Option (Grid 12) := box12112_22_gram599_run0Rows.map Grid.ofRows
theorem box12112_22_gram599_run0_eq : (box12112_22_gram598_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram599_run0 := by decide +kernel

theorem box12112_22_gram599_run : box12112_22_gram598_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram599_run0 :=
  box12112_22_gram599_run0_eq

def box12112_22_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram599_run0 0 0 3 6 (42124539886282) false).map Grid.toRows)
def box12112_22_gram599_left : Option (Grid 12) := box12112_22_gram599_leftRows.map Grid.ofRows
theorem box12112_22_gram599_left_eq : splitChild? row12112Orientation.signs box12112_22_gram599_run0 0 0 3 6 (42124539886282) false = box12112_22_gram599_left := by decide +kernel

def box12112_22_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram599_run0 0 0 3 6 (42124539886282) true).map Grid.toRows)
def box12112_22_gram599_right : Option (Grid 12) := box12112_22_gram599_rightRows.map Grid.ofRows
theorem box12112_22_gram599_right_eq : splitChild? row12112Orientation.signs box12112_22_gram599_run0 0 0 3 6 (42124539886282) true = box12112_22_gram599_right := by decide +kernel

def box12112_22_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram598_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
def box12112_22_gram650_run0 : Option (Grid 12) := box12112_22_gram650_run0Rows.map Grid.ofRows
theorem box12112_22_gram650_run0_eq : (box12112_22_gram598_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_22_gram650_run0 := by decide +kernel

theorem box12112_22_gram650_run : box12112_22_gram598_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_22_gram650_run0 :=
  box12112_22_gram650_run0_eq

def box12112_22_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram650_run0 0 0 3 6 (42124539886282) false).map Grid.toRows)
def box12112_22_gram650_left : Option (Grid 12) := box12112_22_gram650_leftRows.map Grid.ofRows
theorem box12112_22_gram650_left_eq : splitChild? row12112Orientation.signs box12112_22_gram650_run0 0 0 3 6 (42124539886282) false = box12112_22_gram650_left := by decide +kernel

def box12112_22_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram650_run0 0 0 3 6 (42124539886282) true).map Grid.toRows)
def box12112_22_gram650_right : Option (Grid 12) := box12112_22_gram650_rightRows.map Grid.ofRows
theorem box12112_22_gram650_right_eq : splitChild? row12112Orientation.signs box12112_22_gram650_run0 0 0 3 6 (42124539886282) true = box12112_22_gram650_right := by decide +kernel

def box12112_22_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram565_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_22_gram707_run0 : Option (Grid 12) := box12112_22_gram707_run0Rows.map Grid.ofRows
theorem box12112_22_gram707_run0_eq : (box12112_22_gram565_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_22_gram707_run0 := by decide +kernel

theorem box12112_22_gram707_run : box12112_22_gram565_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_22_gram707_run0 :=
  box12112_22_gram707_run0_eq

def box12112_22_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram707_run0 0 0 2 8 (-162401289652455) false).map Grid.toRows)
def box12112_22_gram707_left : Option (Grid 12) := box12112_22_gram707_leftRows.map Grid.ofRows
theorem box12112_22_gram707_left_eq : splitChild? row12112Orientation.signs box12112_22_gram707_run0 0 0 2 8 (-162401289652455) false = box12112_22_gram707_left := by decide +kernel

def box12112_22_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram707_run0 0 0 2 8 (-162401289652455) true).map Grid.toRows)
def box12112_22_gram707_right : Option (Grid 12) := box12112_22_gram707_rightRows.map Grid.ofRows
theorem box12112_22_gram707_right_eq : splitChild? row12112Orientation.signs box12112_22_gram707_run0 0 0 2 8 (-162401289652455) true = box12112_22_gram707_right := by decide +kernel

def box12112_22_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram707_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_22_gram729_run0 : Option (Grid 12) := box12112_22_gram729_run0Rows.map Grid.ofRows
theorem box12112_22_gram729_run0_eq : (box12112_22_gram707_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_22_gram729_run0 := by decide +kernel

theorem box12112_22_gram729_run : box12112_22_gram707_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_22_gram729_run0 :=
  box12112_22_gram729_run0_eq

def box12112_22_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram729_run0 0 0 2 3 (51643355269020) false).map Grid.toRows)
def box12112_22_gram729_left : Option (Grid 12) := box12112_22_gram729_leftRows.map Grid.ofRows
theorem box12112_22_gram729_left_eq : splitChild? row12112Orientation.signs box12112_22_gram729_run0 0 0 2 3 (51643355269020) false = box12112_22_gram729_left := by decide +kernel

def box12112_22_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram729_run0 0 0 2 3 (51643355269020) true).map Grid.toRows)
def box12112_22_gram729_right : Option (Grid 12) := box12112_22_gram729_rightRows.map Grid.ofRows
theorem box12112_22_gram729_right_eq : splitChild? row12112Orientation.signs box12112_22_gram729_run0 0 0 2 3 (51643355269020) true = box12112_22_gram729_right := by decide +kernel

def box12112_22_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram563_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_22_gram799_run0 : Option (Grid 12) := box12112_22_gram799_run0Rows.map Grid.ofRows
theorem box12112_22_gram799_run0_eq : (box12112_22_gram563_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram799_run0 := by decide +kernel

theorem box12112_22_gram799_run : box12112_22_gram563_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram799_run0 :=
  box12112_22_gram799_run0_eq

def box12112_22_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram799_run0 0 0 2 3 (89728930153821) false).map Grid.toRows)
def box12112_22_gram799_left : Option (Grid 12) := box12112_22_gram799_leftRows.map Grid.ofRows
theorem box12112_22_gram799_left_eq : splitChild? row12112Orientation.signs box12112_22_gram799_run0 0 0 2 3 (89728930153821) false = box12112_22_gram799_left := by decide +kernel

def box12112_22_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram799_run0 0 0 2 3 (89728930153821) true).map Grid.toRows)
def box12112_22_gram799_right : Option (Grid 12) := box12112_22_gram799_rightRows.map Grid.ofRows
theorem box12112_22_gram799_right_eq : splitChild? row12112Orientation.signs box12112_22_gram799_run0 0 0 2 3 (89728930153821) true = box12112_22_gram799_right := by decide +kernel

theorem box12112_22_gram800_run : box12112_22_gram799_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram799_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram799_left

def box12112_22_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram799_left 0 0 3 6 (65826233626562) false).map Grid.toRows)
def box12112_22_gram800_left : Option (Grid 12) := box12112_22_gram800_leftRows.map Grid.ofRows
theorem box12112_22_gram800_left_eq : splitChild? row12112Orientation.signs box12112_22_gram799_left 0 0 3 6 (65826233626562) false = box12112_22_gram800_left := by decide +kernel

def box12112_22_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram799_left 0 0 3 6 (65826233626562) true).map Grid.toRows)
def box12112_22_gram800_right : Option (Grid 12) := box12112_22_gram800_rightRows.map Grid.ofRows
theorem box12112_22_gram800_right_eq : splitChild? row12112Orientation.signs box12112_22_gram799_left 0 0 3 6 (65826233626562) true = box12112_22_gram800_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
