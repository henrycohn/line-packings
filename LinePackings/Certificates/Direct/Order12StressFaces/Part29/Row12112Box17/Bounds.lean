module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_17_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206928088347442, 207112806300908)))).map Grid.toRows)
def box12112_17_start : Option (Grid 12) := box12112_17_startRows.map Grid.ofRows
theorem box12112_17_start_eq : (some (angleStart row12112Pattern row12112Cuts (206928088347442, 207112806300908))) = box12112_17_start := by decide +kernel

def box12112_17_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_17_gram0_run0 : Option (Grid 12) := box12112_17_gram0_run0Rows.map Grid.ofRows
theorem box12112_17_gram0_run0_eq : (box12112_17_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_17_gram0_run0 := by decide +kernel

theorem box12112_17_gram0_run : box12112_17_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_17_gram0_run0 :=
  box12112_17_gram0_run0_eq

def box12112_17_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_run0 0 0 3 6 (16341697610649) false).map Grid.toRows)
def box12112_17_gram0_left : Option (Grid 12) := box12112_17_gram0_leftRows.map Grid.ofRows
theorem box12112_17_gram0_left_eq : splitChild? row12112Orientation.signs box12112_17_gram0_run0 0 0 3 6 (16341697610649) false = box12112_17_gram0_left := by decide +kernel

def box12112_17_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_run0 0 0 3 6 (16341697610649) true).map Grid.toRows)
def box12112_17_gram0_right : Option (Grid 12) := box12112_17_gram0_rightRows.map Grid.ofRows
theorem box12112_17_gram0_right_eq : splitChild? row12112Orientation.signs box12112_17_gram0_run0 0 0 3 6 (16341697610649) true = box12112_17_gram0_right := by decide +kernel

theorem box12112_17_gram1_run : box12112_17_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram0_left

def box12112_17_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_left 0 0 3 6 (-79043856734480) false).map Grid.toRows)
def box12112_17_gram1_left : Option (Grid 12) := box12112_17_gram1_leftRows.map Grid.ofRows
theorem box12112_17_gram1_left_eq : splitChild? row12112Orientation.signs box12112_17_gram0_left 0 0 3 6 (-79043856734480) false = box12112_17_gram1_left := by decide +kernel

def box12112_17_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_left 0 0 3 6 (-79043856734480) true).map Grid.toRows)
def box12112_17_gram1_right : Option (Grid 12) := box12112_17_gram1_rightRows.map Grid.ofRows
theorem box12112_17_gram1_right_eq : splitChild? row12112Orientation.signs box12112_17_gram0_left 0 0 3 6 (-79043856734480) true = box12112_17_gram1_right := by decide +kernel

theorem box12112_17_gram69_run : box12112_17_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram1_right

def box12112_17_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram1_right 0 0 2 8 (-114943392244299) false).map Grid.toRows)
def box12112_17_gram69_left : Option (Grid 12) := box12112_17_gram69_leftRows.map Grid.ofRows
theorem box12112_17_gram69_left_eq : splitChild? row12112Orientation.signs box12112_17_gram1_right 0 0 2 8 (-114943392244299) false = box12112_17_gram69_left := by decide +kernel

def box12112_17_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram1_right 0 0 2 8 (-114943392244299) true).map Grid.toRows)
def box12112_17_gram69_right : Option (Grid 12) := box12112_17_gram69_rightRows.map Grid.ofRows
theorem box12112_17_gram69_right_eq : splitChild? row12112Orientation.signs box12112_17_gram1_right 0 0 2 8 (-114943392244299) true = box12112_17_gram69_right := by decide +kernel

def box12112_17_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram69_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_17_gram70_run0 : Option (Grid 12) := box12112_17_gram70_run0Rows.map Grid.ofRows
theorem box12112_17_gram70_run0_eq : (box12112_17_gram69_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_17_gram70_run0 := by decide +kernel

theorem box12112_17_gram70_run : box12112_17_gram69_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_17_gram70_run0 :=
  box12112_17_gram70_run0_eq

def box12112_17_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram70_run0 0 0 2 3 (77757263839666) false).map Grid.toRows)
def box12112_17_gram70_left : Option (Grid 12) := box12112_17_gram70_leftRows.map Grid.ofRows
theorem box12112_17_gram70_left_eq : splitChild? row12112Orientation.signs box12112_17_gram70_run0 0 0 2 3 (77757263839666) false = box12112_17_gram70_left := by decide +kernel

def box12112_17_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram70_run0 0 0 2 3 (77757263839666) true).map Grid.toRows)
def box12112_17_gram70_right : Option (Grid 12) := box12112_17_gram70_rightRows.map Grid.ofRows
theorem box12112_17_gram70_right_eq : splitChild? row12112Orientation.signs box12112_17_gram70_run0 0 0 2 3 (77757263839666) true = box12112_17_gram70_right := by decide +kernel

def box12112_17_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram70_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_17_gram71_run0 : Option (Grid 12) := box12112_17_gram71_run0Rows.map Grid.ofRows
theorem box12112_17_gram71_run0_eq : (box12112_17_gram70_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_17_gram71_run0 := by decide +kernel

theorem box12112_17_gram71_run : box12112_17_gram70_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_17_gram71_run0 :=
  box12112_17_gram71_run0_eq

def box12112_17_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram71_run0 0 0 3 6 (-31351079561916) false).map Grid.toRows)
def box12112_17_gram71_left : Option (Grid 12) := box12112_17_gram71_leftRows.map Grid.ofRows
theorem box12112_17_gram71_left_eq : splitChild? row12112Orientation.signs box12112_17_gram71_run0 0 0 3 6 (-31351079561916) false = box12112_17_gram71_left := by decide +kernel

def box12112_17_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram71_run0 0 0 3 6 (-31351079561916) true).map Grid.toRows)
def box12112_17_gram71_right : Option (Grid 12) := box12112_17_gram71_rightRows.map Grid.ofRows
theorem box12112_17_gram71_right_eq : splitChild? row12112Orientation.signs box12112_17_gram71_run0 0 0 3 6 (-31351079561916) true = box12112_17_gram71_right := by decide +kernel

theorem box12112_17_gram72_run : box12112_17_gram71_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram71_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram71_left

def box12112_17_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram71_left 0 0 2 8 (-161028099272604) false).map Grid.toRows)
def box12112_17_gram72_left : Option (Grid 12) := box12112_17_gram72_leftRows.map Grid.ofRows
theorem box12112_17_gram72_left_eq : splitChild? row12112Orientation.signs box12112_17_gram71_left 0 0 2 8 (-161028099272604) false = box12112_17_gram72_left := by decide +kernel

def box12112_17_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram71_left 0 0 2 8 (-161028099272604) true).map Grid.toRows)
def box12112_17_gram72_right : Option (Grid 12) := box12112_17_gram72_rightRows.map Grid.ofRows
theorem box12112_17_gram72_right_eq : splitChild? row12112Orientation.signs box12112_17_gram71_left 0 0 2 8 (-161028099272604) true = box12112_17_gram72_right := by decide +kernel

def box12112_17_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram71_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_17_gram147_run0 : Option (Grid 12) := box12112_17_gram147_run0Rows.map Grid.ofRows
theorem box12112_17_gram147_run0_eq : (box12112_17_gram71_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_17_gram147_run0 := by decide +kernel

theorem box12112_17_gram147_run : box12112_17_gram71_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_17_gram147_run0 :=
  box12112_17_gram147_run0_eq

def box12112_17_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_run0 0 0 2 8 (-161028099272604) false).map Grid.toRows)
def box12112_17_gram147_left : Option (Grid 12) := box12112_17_gram147_leftRows.map Grid.ofRows
theorem box12112_17_gram147_left_eq : splitChild? row12112Orientation.signs box12112_17_gram147_run0 0 0 2 8 (-161028099272604) false = box12112_17_gram147_left := by decide +kernel

def box12112_17_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_run0 0 0 2 8 (-161028099272604) true).map Grid.toRows)
def box12112_17_gram147_right : Option (Grid 12) := box12112_17_gram147_rightRows.map Grid.ofRows
theorem box12112_17_gram147_right_eq : splitChild? row12112Orientation.signs box12112_17_gram147_run0 0 0 2 8 (-161028099272604) true = box12112_17_gram147_right := by decide +kernel

theorem box12112_17_gram181_run : box12112_17_gram147_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram147_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram147_right

def box12112_17_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_right 0 0 2 3 (50265621013678) false).map Grid.toRows)
def box12112_17_gram181_left : Option (Grid 12) := box12112_17_gram181_leftRows.map Grid.ofRows
theorem box12112_17_gram181_left_eq : splitChild? row12112Orientation.signs box12112_17_gram147_right 0 0 2 3 (50265621013678) false = box12112_17_gram181_left := by decide +kernel

def box12112_17_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram147_right 0 0 2 3 (50265621013678) true).map Grid.toRows)
def box12112_17_gram181_right : Option (Grid 12) := box12112_17_gram181_rightRows.map Grid.ofRows
theorem box12112_17_gram181_right_eq : splitChild? row12112Orientation.signs box12112_17_gram147_right 0 0 2 3 (50265621013678) true = box12112_17_gram181_right := by decide +kernel

def box12112_17_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram181_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_17_gram182_run0 : Option (Grid 12) := box12112_17_gram182_run0Rows.map Grid.ofRows
theorem box12112_17_gram182_run0_eq : (box12112_17_gram181_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_17_gram182_run0 := by decide +kernel

theorem box12112_17_gram182_run : box12112_17_gram181_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_17_gram182_run0 :=
  box12112_17_gram182_run0_eq

def box12112_17_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram182_run0 0 0 3 6 (-7504690975634) false).map Grid.toRows)
def box12112_17_gram182_left : Option (Grid 12) := box12112_17_gram182_leftRows.map Grid.ofRows
theorem box12112_17_gram182_left_eq : splitChild? row12112Orientation.signs box12112_17_gram182_run0 0 0 3 6 (-7504690975634) false = box12112_17_gram182_left := by decide +kernel

def box12112_17_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram182_run0 0 0 3 6 (-7504690975634) true).map Grid.toRows)
def box12112_17_gram182_right : Option (Grid 12) := box12112_17_gram182_rightRows.map Grid.ofRows
theorem box12112_17_gram182_right_eq : splitChild? row12112Orientation.signs box12112_17_gram182_run0 0 0 3 6 (-7504690975634) true = box12112_17_gram182_right := by decide +kernel

theorem box12112_17_gram281_run : box12112_17_gram69_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram69_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram69_right

def box12112_17_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram69_right 0 0 2 3 (87517090421528) false).map Grid.toRows)
def box12112_17_gram281_left : Option (Grid 12) := box12112_17_gram281_leftRows.map Grid.ofRows
theorem box12112_17_gram281_left_eq : splitChild? row12112Orientation.signs box12112_17_gram69_right 0 0 2 3 (87517090421528) false = box12112_17_gram281_left := by decide +kernel

def box12112_17_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram69_right 0 0 2 3 (87517090421528) true).map Grid.toRows)
def box12112_17_gram281_right : Option (Grid 12) := box12112_17_gram281_rightRows.map Grid.ofRows
theorem box12112_17_gram281_right_eq : splitChild? row12112Orientation.signs box12112_17_gram69_right 0 0 2 3 (87517090421528) true = box12112_17_gram281_right := by decide +kernel

def box12112_17_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram281_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_17_gram282_run0 : Option (Grid 12) := box12112_17_gram282_run0Rows.map Grid.ofRows
theorem box12112_17_gram282_run0_eq : (box12112_17_gram281_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_17_gram282_run0 := by decide +kernel

theorem box12112_17_gram282_run : box12112_17_gram281_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_17_gram282_run0 :=
  box12112_17_gram282_run0_eq

def box12112_17_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram282_run0 0 0 3 6 (-31351079561916) false).map Grid.toRows)
def box12112_17_gram282_left : Option (Grid 12) := box12112_17_gram282_leftRows.map Grid.ofRows
theorem box12112_17_gram282_left_eq : splitChild? row12112Orientation.signs box12112_17_gram282_run0 0 0 3 6 (-31351079561916) false = box12112_17_gram282_left := by decide +kernel

def box12112_17_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram282_run0 0 0 3 6 (-31351079561916) true).map Grid.toRows)
def box12112_17_gram282_right : Option (Grid 12) := box12112_17_gram282_rightRows.map Grid.ofRows
theorem box12112_17_gram282_right_eq : splitChild? row12112Orientation.signs box12112_17_gram282_run0 0 0 3 6 (-31351079561916) true = box12112_17_gram282_right := by decide +kernel

def box12112_17_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram282_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_17_gram283_run0 : Option (Grid 12) := box12112_17_gram283_run0Rows.map Grid.ofRows
theorem box12112_17_gram283_run0_eq : (box12112_17_gram282_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_17_gram283_run0 := by decide +kernel

theorem box12112_17_gram283_run : box12112_17_gram282_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_17_gram283_run0 :=
  box12112_17_gram283_run0_eq

def box12112_17_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram283_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
def box12112_17_gram283_left : Option (Grid 12) := box12112_17_gram283_leftRows.map Grid.ofRows
theorem box12112_17_gram283_left_eq : splitChild? row12112Orientation.signs box12112_17_gram283_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram283_left := by decide +kernel

def box12112_17_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram283_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
def box12112_17_gram283_right : Option (Grid 12) := box12112_17_gram283_rightRows.map Grid.ofRows
theorem box12112_17_gram283_right_eq : splitChild? row12112Orientation.signs box12112_17_gram283_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram283_right := by decide +kernel

theorem box12112_17_gram284_run : box12112_17_gram283_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram283_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram283_left

def box12112_17_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram283_left 0 0 2 3 (55145534304609) false).map Grid.toRows)
def box12112_17_gram284_left : Option (Grid 12) := box12112_17_gram284_leftRows.map Grid.ofRows
theorem box12112_17_gram284_left_eq : splitChild? row12112Orientation.signs box12112_17_gram283_left 0 0 2 3 (55145534304609) false = box12112_17_gram284_left := by decide +kernel

def box12112_17_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram283_left 0 0 2 3 (55145534304609) true).map Grid.toRows)
def box12112_17_gram284_right : Option (Grid 12) := box12112_17_gram284_rightRows.map Grid.ofRows
theorem box12112_17_gram284_right_eq : splitChild? row12112Orientation.signs box12112_17_gram283_left 0 0 2 3 (55145534304609) true = box12112_17_gram284_right := by decide +kernel

def box12112_17_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram282_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_17_gram352_run0 : Option (Grid 12) := box12112_17_gram352_run0Rows.map Grid.ofRows
theorem box12112_17_gram352_run0_eq : (box12112_17_gram282_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_17_gram352_run0 := by decide +kernel

theorem box12112_17_gram352_run : box12112_17_gram282_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_17_gram352_run0 :=
  box12112_17_gram352_run0_eq

def box12112_17_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram352_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
def box12112_17_gram352_left : Option (Grid 12) := box12112_17_gram352_leftRows.map Grid.ofRows
theorem box12112_17_gram352_left_eq : splitChild? row12112Orientation.signs box12112_17_gram352_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram352_left := by decide +kernel

def box12112_17_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram352_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
def box12112_17_gram352_right : Option (Grid 12) := box12112_17_gram352_rightRows.map Grid.ofRows
theorem box12112_17_gram352_right_eq : splitChild? row12112Orientation.signs box12112_17_gram352_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram352_right := by decide +kernel

theorem box12112_17_gram353_run : box12112_17_gram352_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram352_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram352_left

def box12112_17_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram352_left 0 0 2 3 (55145534304609) false).map Grid.toRows)
def box12112_17_gram353_left : Option (Grid 12) := box12112_17_gram353_leftRows.map Grid.ofRows
theorem box12112_17_gram353_left_eq : splitChild? row12112Orientation.signs box12112_17_gram352_left 0 0 2 3 (55145534304609) false = box12112_17_gram353_left := by decide +kernel

def box12112_17_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram352_left 0 0 2 3 (55145534304609) true).map Grid.toRows)
def box12112_17_gram353_right : Option (Grid 12) := box12112_17_gram353_rightRows.map Grid.ofRows
theorem box12112_17_gram353_right_eq : splitChild? row12112Orientation.signs box12112_17_gram352_left 0 0 2 3 (55145534304609) true = box12112_17_gram353_right := by decide +kernel

def box12112_17_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram353_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_17_gram361_run0 : Option (Grid 12) := box12112_17_gram361_run0Rows.map Grid.ofRows
theorem box12112_17_gram361_run0_eq : (box12112_17_gram353_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_17_gram361_run0 := by decide +kernel

theorem box12112_17_gram361_run : box12112_17_gram353_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_17_gram361_run0 :=
  box12112_17_gram361_run0_eq

def box12112_17_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram361_run0 0 0 3 6 (-7504690975634) false).map Grid.toRows)
def box12112_17_gram361_left : Option (Grid 12) := box12112_17_gram361_leftRows.map Grid.ofRows
theorem box12112_17_gram361_left_eq : splitChild? row12112Orientation.signs box12112_17_gram361_run0 0 0 3 6 (-7504690975634) false = box12112_17_gram361_left := by decide +kernel

def box12112_17_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram361_run0 0 0 3 6 (-7504690975634) true).map Grid.toRows)
def box12112_17_gram361_right : Option (Grid 12) := box12112_17_gram361_rightRows.map Grid.ofRows
theorem box12112_17_gram361_right_eq : splitChild? row12112Orientation.signs box12112_17_gram361_run0 0 0 3 6 (-7504690975634) true = box12112_17_gram361_right := by decide +kernel

theorem box12112_17_gram454_run : box12112_17_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram0_right

def box12112_17_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_right 0 0 3 6 (111727251955778) false).map Grid.toRows)
def box12112_17_gram454_left : Option (Grid 12) := box12112_17_gram454_leftRows.map Grid.ofRows
theorem box12112_17_gram454_left_eq : splitChild? row12112Orientation.signs box12112_17_gram0_right 0 0 3 6 (111727251955778) false = box12112_17_gram454_left := by decide +kernel

def box12112_17_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram0_right 0 0 3 6 (111727251955778) true).map Grid.toRows)
def box12112_17_gram454_right : Option (Grid 12) := box12112_17_gram454_rightRows.map Grid.ofRows
theorem box12112_17_gram454_right_eq : splitChild? row12112Orientation.signs box12112_17_gram0_right 0 0 3 6 (111727251955778) true = box12112_17_gram454_right := by decide +kernel

theorem box12112_17_gram455_run : box12112_17_gram454_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram454_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram454_left

def box12112_17_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram454_left 0 0 2 8 (-114943392244299) false).map Grid.toRows)
def box12112_17_gram455_left : Option (Grid 12) := box12112_17_gram455_leftRows.map Grid.ofRows
theorem box12112_17_gram455_left_eq : splitChild? row12112Orientation.signs box12112_17_gram454_left 0 0 2 8 (-114943392244299) false = box12112_17_gram455_left := by decide +kernel

def box12112_17_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram454_left 0 0 2 8 (-114943392244299) true).map Grid.toRows)
def box12112_17_gram455_right : Option (Grid 12) := box12112_17_gram455_rightRows.map Grid.ofRows
theorem box12112_17_gram455_right_eq : splitChild? row12112Orientation.signs box12112_17_gram454_left 0 0 2 8 (-114943392244299) true = box12112_17_gram455_right := by decide +kernel

def box12112_17_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram455_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_17_gram456_run0 : Option (Grid 12) := box12112_17_gram456_run0Rows.map Grid.ofRows
theorem box12112_17_gram456_run0_eq : (box12112_17_gram455_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_17_gram456_run0 := by decide +kernel

theorem box12112_17_gram456_run : box12112_17_gram455_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_17_gram456_run0 :=
  box12112_17_gram456_run0_eq

def box12112_17_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram456_run0 0 0 2 3 (77757263839666) false).map Grid.toRows)
def box12112_17_gram456_left : Option (Grid 12) := box12112_17_gram456_leftRows.map Grid.ofRows
theorem box12112_17_gram456_left_eq : splitChild? row12112Orientation.signs box12112_17_gram456_run0 0 0 2 3 (77757263839666) false = box12112_17_gram456_left := by decide +kernel

def box12112_17_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram456_run0 0 0 2 3 (77757263839666) true).map Grid.toRows)
def box12112_17_gram456_right : Option (Grid 12) := box12112_17_gram456_rightRows.map Grid.ofRows
theorem box12112_17_gram456_right_eq : splitChild? row12112Orientation.signs box12112_17_gram456_run0 0 0 2 3 (77757263839666) true = box12112_17_gram456_right := by decide +kernel

theorem box12112_17_gram457_run : box12112_17_gram456_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram456_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram456_left

def box12112_17_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram456_left 0 0 3 6 (64034474783213) false).map Grid.toRows)
def box12112_17_gram457_left : Option (Grid 12) := box12112_17_gram457_leftRows.map Grid.ofRows
theorem box12112_17_gram457_left_eq : splitChild? row12112Orientation.signs box12112_17_gram456_left 0 0 3 6 (64034474783213) false = box12112_17_gram457_left := by decide +kernel

def box12112_17_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram456_left 0 0 3 6 (64034474783213) true).map Grid.toRows)
def box12112_17_gram457_right : Option (Grid 12) := box12112_17_gram457_rightRows.map Grid.ofRows
theorem box12112_17_gram457_right_eq : splitChild? row12112Orientation.signs box12112_17_gram456_left 0 0 3 6 (64034474783213) true = box12112_17_gram457_right := by decide +kernel

def box12112_17_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram457_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_17_gram458_run0 : Option (Grid 12) := box12112_17_gram458_run0Rows.map Grid.ofRows
theorem box12112_17_gram458_run0_eq : (box12112_17_gram457_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_17_gram458_run0 := by decide +kernel

theorem box12112_17_gram458_run : box12112_17_gram457_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_17_gram458_run0 :=
  box12112_17_gram458_run0_eq

def box12112_17_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_run0 0 0 2 8 (-161028099272604) false).map Grid.toRows)
def box12112_17_gram458_left : Option (Grid 12) := box12112_17_gram458_leftRows.map Grid.ofRows
theorem box12112_17_gram458_left_eq : splitChild? row12112Orientation.signs box12112_17_gram458_run0 0 0 2 8 (-161028099272604) false = box12112_17_gram458_left := by decide +kernel

def box12112_17_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_run0 0 0 2 8 (-161028099272604) true).map Grid.toRows)
def box12112_17_gram458_right : Option (Grid 12) := box12112_17_gram458_rightRows.map Grid.ofRows
theorem box12112_17_gram458_right_eq : splitChild? row12112Orientation.signs box12112_17_gram458_run0 0 0 2 8 (-161028099272604) true = box12112_17_gram458_right := by decide +kernel

theorem box12112_17_gram484_run : box12112_17_gram458_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram458_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram458_right

def box12112_17_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_right 0 0 2 3 (50265621013678) false).map Grid.toRows)
def box12112_17_gram484_left : Option (Grid 12) := box12112_17_gram484_leftRows.map Grid.ofRows
theorem box12112_17_gram484_left_eq : splitChild? row12112Orientation.signs box12112_17_gram458_right 0 0 2 3 (50265621013678) false = box12112_17_gram484_left := by decide +kernel

def box12112_17_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_right 0 0 2 3 (50265621013678) true).map Grid.toRows)
def box12112_17_gram484_right : Option (Grid 12) := box12112_17_gram484_rightRows.map Grid.ofRows
theorem box12112_17_gram484_right_eq : splitChild? row12112Orientation.signs box12112_17_gram458_right 0 0 2 3 (50265621013678) true = box12112_17_gram484_right := by decide +kernel

def box12112_17_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram484_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_17_gram528_run0 : Option (Grid 12) := box12112_17_gram528_run0Rows.map Grid.ofRows
theorem box12112_17_gram528_run0_eq : (box12112_17_gram484_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_17_gram528_run0 := by decide +kernel

theorem box12112_17_gram528_run : box12112_17_gram484_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_17_gram528_run0 :=
  box12112_17_gram528_run0_eq

def box12112_17_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram528_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
def box12112_17_gram528_left : Option (Grid 12) := box12112_17_gram528_leftRows.map Grid.ofRows
theorem box12112_17_gram528_left_eq : splitChild? row12112Orientation.signs box12112_17_gram528_run0 0 0 3 6 (40188086196931) false = box12112_17_gram528_left := by decide +kernel

def box12112_17_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram528_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
def box12112_17_gram528_right : Option (Grid 12) := box12112_17_gram528_rightRows.map Grid.ofRows
theorem box12112_17_gram528_right_eq : splitChild? row12112Orientation.signs box12112_17_gram528_run0 0 0 3 6 (40188086196931) true = box12112_17_gram528_right := by decide +kernel

def box12112_17_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram457_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_17_gram575_run0 : Option (Grid 12) := box12112_17_gram575_run0Rows.map Grid.ofRows
theorem box12112_17_gram575_run0_eq : (box12112_17_gram457_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_17_gram575_run0 := by decide +kernel

theorem box12112_17_gram575_run : box12112_17_gram457_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_17_gram575_run0 :=
  box12112_17_gram575_run0_eq

def box12112_17_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram575_run0 0 0 2 8 (-161028099272604) false).map Grid.toRows)
def box12112_17_gram575_left : Option (Grid 12) := box12112_17_gram575_leftRows.map Grid.ofRows
theorem box12112_17_gram575_left_eq : splitChild? row12112Orientation.signs box12112_17_gram575_run0 0 0 2 8 (-161028099272604) false = box12112_17_gram575_left := by decide +kernel

def box12112_17_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram575_run0 0 0 2 8 (-161028099272604) true).map Grid.toRows)
def box12112_17_gram575_right : Option (Grid 12) := box12112_17_gram575_rightRows.map Grid.ofRows
theorem box12112_17_gram575_right_eq : splitChild? row12112Orientation.signs box12112_17_gram575_run0 0 0 2 8 (-161028099272604) true = box12112_17_gram575_right := by decide +kernel

def box12112_17_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram455_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_17_gram639_run0 : Option (Grid 12) := box12112_17_gram639_run0Rows.map Grid.ofRows
theorem box12112_17_gram639_run0_eq : (box12112_17_gram455_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_17_gram639_run0 := by decide +kernel

theorem box12112_17_gram639_run : box12112_17_gram455_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_17_gram639_run0 :=
  box12112_17_gram639_run0_eq

def box12112_17_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram639_run0 0 0 2 3 (87685915679608) false).map Grid.toRows)
def box12112_17_gram639_left : Option (Grid 12) := box12112_17_gram639_leftRows.map Grid.ofRows
theorem box12112_17_gram639_left_eq : splitChild? row12112Orientation.signs box12112_17_gram639_run0 0 0 2 3 (87685915679608) false = box12112_17_gram639_left := by decide +kernel

def box12112_17_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram639_run0 0 0 2 3 (87685915679608) true).map Grid.toRows)
def box12112_17_gram639_right : Option (Grid 12) := box12112_17_gram639_rightRows.map Grid.ofRows
theorem box12112_17_gram639_right_eq : splitChild? row12112Orientation.signs box12112_17_gram639_run0 0 0 2 3 (87685915679608) true = box12112_17_gram639_right := by decide +kernel

theorem box12112_17_gram640_run : box12112_17_gram639_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram639_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram639_left

def box12112_17_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram639_left 0 0 3 6 (64034474783213) false).map Grid.toRows)
def box12112_17_gram640_left : Option (Grid 12) := box12112_17_gram640_leftRows.map Grid.ofRows
theorem box12112_17_gram640_left_eq : splitChild? row12112Orientation.signs box12112_17_gram639_left 0 0 3 6 (64034474783213) false = box12112_17_gram640_left := by decide +kernel

def box12112_17_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram639_left 0 0 3 6 (64034474783213) true).map Grid.toRows)
def box12112_17_gram640_right : Option (Grid 12) := box12112_17_gram640_rightRows.map Grid.ofRows
theorem box12112_17_gram640_right_eq : splitChild? row12112Orientation.signs box12112_17_gram639_left 0 0 3 6 (64034474783213) true = box12112_17_gram640_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
