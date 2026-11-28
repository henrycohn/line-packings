module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206004498580110, 206189216533576)))).map Grid.toRows)
def box12112_12_start : Option (Grid 12) := box12112_12_startRows.map Grid.ofRows
theorem box12112_12_start_eq : (some (angleStart row12112Pattern row12112Cuts (206004498580110, 206189216533576))) = box12112_12_start := by decide +kernel

def box12112_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_start.bind (run row12112Orientation.signs 2 0xb3874031))).map Grid.toRows)
def box12112_12_gram0_run0 : Option (Grid 12) := box12112_12_gram0_run0Rows.map Grid.ofRows
theorem box12112_12_gram0_run0_eq : (box12112_12_start.bind (run row12112Orientation.signs 2 0xb3874031)) = box12112_12_gram0_run0 := by decide +kernel

theorem box12112_12_gram0_run : box12112_12_start.bind (run row12112Orientation.signs 2 0xb3874031) = box12112_12_gram0_run0 :=
  box12112_12_gram0_run0_eq

def box12112_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_run0 0 0 3 6 (14287267407735) false).map Grid.toRows)
def box12112_12_gram0_left : Option (Grid 12) := box12112_12_gram0_leftRows.map Grid.ofRows
theorem box12112_12_gram0_left_eq : splitChild? row12112Orientation.signs box12112_12_gram0_run0 0 0 3 6 (14287267407735) false = box12112_12_gram0_left := by decide +kernel

def box12112_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_run0 0 0 3 6 (14287267407735) true).map Grid.toRows)
def box12112_12_gram0_right : Option (Grid 12) := box12112_12_gram0_rightRows.map Grid.ofRows
theorem box12112_12_gram0_right_eq : splitChild? row12112Orientation.signs box12112_12_gram0_run0 0 0 3 6 (14287267407735) true = box12112_12_gram0_right := by decide +kernel

theorem box12112_12_gram1_run : box12112_12_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram0_left

def box12112_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_left 0 0 3 6 (-81663707155186) false).map Grid.toRows)
def box12112_12_gram1_left : Option (Grid 12) := box12112_12_gram1_leftRows.map Grid.ofRows
theorem box12112_12_gram1_left_eq : splitChild? row12112Orientation.signs box12112_12_gram0_left 0 0 3 6 (-81663707155186) false = box12112_12_gram1_left := by decide +kernel

def box12112_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_left 0 0 3 6 (-81663707155186) true).map Grid.toRows)
def box12112_12_gram1_right : Option (Grid 12) := box12112_12_gram1_rightRows.map Grid.ofRows
theorem box12112_12_gram1_right_eq : splitChild? row12112Orientation.signs box12112_12_gram0_left 0 0 3 6 (-81663707155186) true = box12112_12_gram1_right := by decide +kernel

theorem box12112_12_gram61_run : box12112_12_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram1_right

def box12112_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram1_right 0 0 2 8 (-113126662309777) false).map Grid.toRows)
def box12112_12_gram61_left : Option (Grid 12) := box12112_12_gram61_leftRows.map Grid.ofRows
theorem box12112_12_gram61_left_eq : splitChild? row12112Orientation.signs box12112_12_gram1_right 0 0 2 8 (-113126662309777) false = box12112_12_gram61_left := by decide +kernel

def box12112_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram1_right 0 0 2 8 (-113126662309777) true).map Grid.toRows)
def box12112_12_gram61_right : Option (Grid 12) := box12112_12_gram61_rightRows.map Grid.ofRows
theorem box12112_12_gram61_right_eq : splitChild? row12112Orientation.signs box12112_12_gram1_right 0 0 2 8 (-113126662309777) true = box12112_12_gram61_right := by decide +kernel

def box12112_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram61_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_12_gram62_run0 : Option (Grid 12) := box12112_12_gram62_run0Rows.map Grid.ofRows
theorem box12112_12_gram62_run0_eq : (box12112_12_gram61_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_12_gram62_run0 := by decide +kernel

theorem box12112_12_gram62_run : box12112_12_gram61_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_12_gram62_run0 :=
  box12112_12_gram62_run0_eq

def box12112_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram62_run0 0 0 2 3 (77665065898573) false).map Grid.toRows)
def box12112_12_gram62_left : Option (Grid 12) := box12112_12_gram62_leftRows.map Grid.ofRows
theorem box12112_12_gram62_left_eq : splitChild? row12112Orientation.signs box12112_12_gram62_run0 0 0 2 3 (77665065898573) false = box12112_12_gram62_left := by decide +kernel

def box12112_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram62_run0 0 0 2 3 (77665065898573) true).map Grid.toRows)
def box12112_12_gram62_right : Option (Grid 12) := box12112_12_gram62_rightRows.map Grid.ofRows
theorem box12112_12_gram62_right_eq : splitChild? row12112Orientation.signs box12112_12_gram62_run0 0 0 2 3 (77665065898573) true = box12112_12_gram62_right := by decide +kernel

def box12112_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram62_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_12_gram63_run0 : Option (Grid 12) := box12112_12_gram63_run0Rows.map Grid.ofRows
theorem box12112_12_gram63_run0_eq : (box12112_12_gram62_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_12_gram63_run0 := by decide +kernel

theorem box12112_12_gram63_run : box12112_12_gram62_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_12_gram63_run0 :=
  box12112_12_gram63_run0_eq

def box12112_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram63_run0 0 0 3 6 (-33688219873726) false).map Grid.toRows)
def box12112_12_gram63_left : Option (Grid 12) := box12112_12_gram63_leftRows.map Grid.ofRows
theorem box12112_12_gram63_left_eq : splitChild? row12112Orientation.signs box12112_12_gram63_run0 0 0 3 6 (-33688219873726) false = box12112_12_gram63_left := by decide +kernel

def box12112_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram63_run0 0 0 3 6 (-33688219873726) true).map Grid.toRows)
def box12112_12_gram63_right : Option (Grid 12) := box12112_12_gram63_rightRows.map Grid.ofRows
theorem box12112_12_gram63_right_eq : splitChild? row12112Orientation.signs box12112_12_gram63_run0 0 0 3 6 (-33688219873726) true = box12112_12_gram63_right := by decide +kernel

def box12112_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram63_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_12_gram129_run0 : Option (Grid 12) := box12112_12_gram129_run0Rows.map Grid.ofRows
theorem box12112_12_gram129_run0_eq : (box12112_12_gram63_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_12_gram129_run0 := by decide +kernel

theorem box12112_12_gram129_run : box12112_12_gram63_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_12_gram129_run0 :=
  box12112_12_gram129_run0_eq

def box12112_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_run0 0 0 2 8 (-159657939421677) false).map Grid.toRows)
def box12112_12_gram129_left : Option (Grid 12) := box12112_12_gram129_leftRows.map Grid.ofRows
theorem box12112_12_gram129_left_eq : splitChild? row12112Orientation.signs box12112_12_gram129_run0 0 0 2 8 (-159657939421677) false = box12112_12_gram129_left := by decide +kernel

def box12112_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_run0 0 0 2 8 (-159657939421677) true).map Grid.toRows)
def box12112_12_gram129_right : Option (Grid 12) := box12112_12_gram129_rightRows.map Grid.ofRows
theorem box12112_12_gram129_right_eq : splitChild? row12112Orientation.signs box12112_12_gram129_run0 0 0 2 8 (-159657939421677) true = box12112_12_gram129_right := by decide +kernel

theorem box12112_12_gram130_run : box12112_12_gram129_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram129_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram129_left

def box12112_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_left 0 0 2 3 (47772496462076) false).map Grid.toRows)
def box12112_12_gram130_left : Option (Grid 12) := box12112_12_gram130_leftRows.map Grid.ofRows
theorem box12112_12_gram130_left_eq : splitChild? row12112Orientation.signs box12112_12_gram129_left 0 0 2 3 (47772496462076) false = box12112_12_gram130_left := by decide +kernel

def box12112_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_left 0 0 2 3 (47772496462076) true).map Grid.toRows)
def box12112_12_gram130_right : Option (Grid 12) := box12112_12_gram130_rightRows.map Grid.ofRows
theorem box12112_12_gram130_right_eq : splitChild? row12112Orientation.signs box12112_12_gram129_left 0 0 2 3 (47772496462076) true = box12112_12_gram130_right := by decide +kernel

def box12112_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram130_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
def box12112_12_gram131_run0 : Option (Grid 12) := box12112_12_gram131_run0Rows.map Grid.ofRows
theorem box12112_12_gram131_run0_eq : (box12112_12_gram130_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_12_gram131_run0 := by decide +kernel

theorem box12112_12_gram131_run : box12112_12_gram130_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_12_gram131_run0 :=
  box12112_12_gram131_run0_eq

def box12112_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram131_run0 0 0 3 6 (-9700476232996) false).map Grid.toRows)
def box12112_12_gram131_left : Option (Grid 12) := box12112_12_gram131_leftRows.map Grid.ofRows
theorem box12112_12_gram131_left_eq : splitChild? row12112Orientation.signs box12112_12_gram131_run0 0 0 3 6 (-9700476232996) false = box12112_12_gram131_left := by decide +kernel

def box12112_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram131_run0 0 0 3 6 (-9700476232996) true).map Grid.toRows)
def box12112_12_gram131_right : Option (Grid 12) := box12112_12_gram131_rightRows.map Grid.ofRows
theorem box12112_12_gram131_right_eq : splitChild? row12112Orientation.signs box12112_12_gram131_run0 0 0 3 6 (-9700476232996) true = box12112_12_gram131_right := by decide +kernel

theorem box12112_12_gram163_run : box12112_12_gram129_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram129_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram129_right

def box12112_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_right 0 0 2 3 (48864586992275) false).map Grid.toRows)
def box12112_12_gram163_left : Option (Grid 12) := box12112_12_gram163_leftRows.map Grid.ofRows
theorem box12112_12_gram163_left_eq : splitChild? row12112Orientation.signs box12112_12_gram129_right 0 0 2 3 (48864586992275) false = box12112_12_gram163_left := by decide +kernel

def box12112_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram129_right 0 0 2 3 (48864586992275) true).map Grid.toRows)
def box12112_12_gram163_right : Option (Grid 12) := box12112_12_gram163_rightRows.map Grid.ofRows
theorem box12112_12_gram163_right_eq : splitChild? row12112Orientation.signs box12112_12_gram129_right 0 0 2 3 (48864586992275) true = box12112_12_gram163_right := by decide +kernel

def box12112_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram163_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_12_gram164_run0 : Option (Grid 12) := box12112_12_gram164_run0Rows.map Grid.ofRows
theorem box12112_12_gram164_run0_eq : (box12112_12_gram163_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_12_gram164_run0 := by decide +kernel

theorem box12112_12_gram164_run : box12112_12_gram163_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_12_gram164_run0 :=
  box12112_12_gram164_run0_eq

def box12112_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram164_run0 0 0 3 6 (-9700476232996) false).map Grid.toRows)
def box12112_12_gram164_left : Option (Grid 12) := box12112_12_gram164_leftRows.map Grid.ofRows
theorem box12112_12_gram164_left_eq : splitChild? row12112Orientation.signs box12112_12_gram164_run0 0 0 3 6 (-9700476232996) false = box12112_12_gram164_left := by decide +kernel

def box12112_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram164_run0 0 0 3 6 (-9700476232996) true).map Grid.toRows)
def box12112_12_gram164_right : Option (Grid 12) := box12112_12_gram164_rightRows.map Grid.ofRows
theorem box12112_12_gram164_right_eq : splitChild? row12112Orientation.signs box12112_12_gram164_run0 0 0 3 6 (-9700476232996) true = box12112_12_gram164_right := by decide +kernel

theorem box12112_12_gram237_run : box12112_12_gram61_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram61_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram61_right

def box12112_12_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram61_right 0 0 2 3 (85484385476250) false).map Grid.toRows)
def box12112_12_gram237_left : Option (Grid 12) := box12112_12_gram237_leftRows.map Grid.ofRows
theorem box12112_12_gram237_left_eq : splitChild? row12112Orientation.signs box12112_12_gram61_right 0 0 2 3 (85484385476250) false = box12112_12_gram237_left := by decide +kernel

def box12112_12_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram61_right 0 0 2 3 (85484385476250) true).map Grid.toRows)
def box12112_12_gram237_right : Option (Grid 12) := box12112_12_gram237_rightRows.map Grid.ofRows
theorem box12112_12_gram237_right_eq : splitChild? row12112Orientation.signs box12112_12_gram61_right 0 0 2 3 (85484385476250) true = box12112_12_gram237_right := by decide +kernel

def box12112_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram237_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_12_gram238_run0 : Option (Grid 12) := box12112_12_gram238_run0Rows.map Grid.ofRows
theorem box12112_12_gram238_run0_eq : (box12112_12_gram237_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_12_gram238_run0 := by decide +kernel

theorem box12112_12_gram238_run : box12112_12_gram237_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_12_gram238_run0 :=
  box12112_12_gram238_run0_eq

def box12112_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram238_run0 0 0 3 6 (-33688219873726) false).map Grid.toRows)
def box12112_12_gram238_left : Option (Grid 12) := box12112_12_gram238_leftRows.map Grid.ofRows
theorem box12112_12_gram238_left_eq : splitChild? row12112Orientation.signs box12112_12_gram238_run0 0 0 3 6 (-33688219873726) false = box12112_12_gram238_left := by decide +kernel

def box12112_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram238_run0 0 0 3 6 (-33688219873726) true).map Grid.toRows)
def box12112_12_gram238_right : Option (Grid 12) := box12112_12_gram238_rightRows.map Grid.ofRows
theorem box12112_12_gram238_right_eq : splitChild? row12112Orientation.signs box12112_12_gram238_run0 0 0 3 6 (-33688219873726) true = box12112_12_gram238_right := by decide +kernel

def box12112_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram238_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_12_gram290_run0 : Option (Grid 12) := box12112_12_gram290_run0Rows.map Grid.ofRows
theorem box12112_12_gram290_run0_eq : (box12112_12_gram238_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_12_gram290_run0 := by decide +kernel

theorem box12112_12_gram290_run : box12112_12_gram238_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_12_gram290_run0 :=
  box12112_12_gram290_run0_eq

def box12112_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram290_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
def box12112_12_gram290_left : Option (Grid 12) := box12112_12_gram290_leftRows.map Grid.ofRows
theorem box12112_12_gram290_left_eq : splitChild? row12112Orientation.signs box12112_12_gram290_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram290_left := by decide +kernel

def box12112_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram290_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
def box12112_12_gram290_right : Option (Grid 12) := box12112_12_gram290_rightRows.map Grid.ofRows
theorem box12112_12_gram290_right_eq : splitChild? row12112Orientation.signs box12112_12_gram290_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram290_right := by decide +kernel

theorem box12112_12_gram364_run : box12112_12_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram0_right

def box12112_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_right 0 0 3 6 (110238241970655) false).map Grid.toRows)
def box12112_12_gram364_left : Option (Grid 12) := box12112_12_gram364_leftRows.map Grid.ofRows
theorem box12112_12_gram364_left_eq : splitChild? row12112Orientation.signs box12112_12_gram0_right 0 0 3 6 (110238241970655) false = box12112_12_gram364_left := by decide +kernel

def box12112_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram0_right 0 0 3 6 (110238241970655) true).map Grid.toRows)
def box12112_12_gram364_right : Option (Grid 12) := box12112_12_gram364_rightRows.map Grid.ofRows
theorem box12112_12_gram364_right_eq : splitChild? row12112Orientation.signs box12112_12_gram0_right 0 0 3 6 (110238241970655) true = box12112_12_gram364_right := by decide +kernel

theorem box12112_12_gram365_run : box12112_12_gram364_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram364_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram364_left

def box12112_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram364_left 0 0 2 8 (-113126662309777) false).map Grid.toRows)
def box12112_12_gram365_left : Option (Grid 12) := box12112_12_gram365_leftRows.map Grid.ofRows
theorem box12112_12_gram365_left_eq : splitChild? row12112Orientation.signs box12112_12_gram364_left 0 0 2 8 (-113126662309777) false = box12112_12_gram365_left := by decide +kernel

def box12112_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram364_left 0 0 2 8 (-113126662309777) true).map Grid.toRows)
def box12112_12_gram365_right : Option (Grid 12) := box12112_12_gram365_rightRows.map Grid.ofRows
theorem box12112_12_gram365_right_eq : splitChild? row12112Orientation.signs box12112_12_gram364_left 0 0 2 8 (-113126662309777) true = box12112_12_gram365_right := by decide +kernel

def box12112_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram365_left.bind (run row12112Orientation.signs 2 0xa2853280))).map Grid.toRows)
def box12112_12_gram366_run0 : Option (Grid 12) := box12112_12_gram366_run0Rows.map Grid.ofRows
theorem box12112_12_gram366_run0_eq : (box12112_12_gram365_left.bind (run row12112Orientation.signs 2 0xa2853280)) = box12112_12_gram366_run0 := by decide +kernel

theorem box12112_12_gram366_run : box12112_12_gram365_left.bind (run row12112Orientation.signs 2 0xa2853280) = box12112_12_gram366_run0 :=
  box12112_12_gram366_run0_eq

def box12112_12_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram366_run0 0 0 2 3 (77665065898573) false).map Grid.toRows)
def box12112_12_gram366_left : Option (Grid 12) := box12112_12_gram366_leftRows.map Grid.ofRows
theorem box12112_12_gram366_left_eq : splitChild? row12112Orientation.signs box12112_12_gram366_run0 0 0 2 3 (77665065898573) false = box12112_12_gram366_left := by decide +kernel

def box12112_12_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram366_run0 0 0 2 3 (77665065898573) true).map Grid.toRows)
def box12112_12_gram366_right : Option (Grid 12) := box12112_12_gram366_rightRows.map Grid.ofRows
theorem box12112_12_gram366_right_eq : splitChild? row12112Orientation.signs box12112_12_gram366_run0 0 0 2 3 (77665065898573) true = box12112_12_gram366_right := by decide +kernel

theorem box12112_12_gram367_run : box12112_12_gram366_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram366_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram366_left

def box12112_12_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram366_left 0 0 3 6 (62262754689195) false).map Grid.toRows)
def box12112_12_gram367_left : Option (Grid 12) := box12112_12_gram367_leftRows.map Grid.ofRows
theorem box12112_12_gram367_left_eq : splitChild? row12112Orientation.signs box12112_12_gram366_left 0 0 3 6 (62262754689195) false = box12112_12_gram367_left := by decide +kernel

def box12112_12_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram366_left 0 0 3 6 (62262754689195) true).map Grid.toRows)
def box12112_12_gram367_right : Option (Grid 12) := box12112_12_gram367_rightRows.map Grid.ofRows
theorem box12112_12_gram367_right_eq : splitChild? row12112Orientation.signs box12112_12_gram366_left 0 0 3 6 (62262754689195) true = box12112_12_gram367_right := by decide +kernel

def box12112_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram367_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_12_gram368_run0 : Option (Grid 12) := box12112_12_gram368_run0Rows.map Grid.ofRows
theorem box12112_12_gram368_run0_eq : (box12112_12_gram367_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_12_gram368_run0 := by decide +kernel

theorem box12112_12_gram368_run : box12112_12_gram367_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_12_gram368_run0 :=
  box12112_12_gram368_run0_eq

def box12112_12_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram368_run0 0 0 2 8 (-159657939421677) false).map Grid.toRows)
def box12112_12_gram368_left : Option (Grid 12) := box12112_12_gram368_leftRows.map Grid.ofRows
theorem box12112_12_gram368_left_eq : splitChild? row12112Orientation.signs box12112_12_gram368_run0 0 0 2 8 (-159657939421677) false = box12112_12_gram368_left := by decide +kernel

def box12112_12_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram368_run0 0 0 2 8 (-159657939421677) true).map Grid.toRows)
def box12112_12_gram368_right : Option (Grid 12) := box12112_12_gram368_rightRows.map Grid.ofRows
theorem box12112_12_gram368_right_eq : splitChild? row12112Orientation.signs box12112_12_gram368_run0 0 0 2 8 (-159657939421677) true = box12112_12_gram368_right := by decide +kernel

theorem box12112_12_gram392_run : box12112_12_gram368_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram368_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram368_right

def box12112_12_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram368_right 0 0 2 3 (48864586992275) false).map Grid.toRows)
def box12112_12_gram392_left : Option (Grid 12) := box12112_12_gram392_leftRows.map Grid.ofRows
theorem box12112_12_gram392_left_eq : splitChild? row12112Orientation.signs box12112_12_gram368_right 0 0 2 3 (48864586992275) false = box12112_12_gram392_left := by decide +kernel

def box12112_12_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram368_right 0 0 2 3 (48864586992275) true).map Grid.toRows)
def box12112_12_gram392_right : Option (Grid 12) := box12112_12_gram392_rightRows.map Grid.ofRows
theorem box12112_12_gram392_right_eq : splitChild? row12112Orientation.signs box12112_12_gram368_right 0 0 2 3 (48864586992275) true = box12112_12_gram392_right := by decide +kernel

def box12112_12_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram365_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_12_gram513_run0 : Option (Grid 12) := box12112_12_gram513_run0Rows.map Grid.ofRows
theorem box12112_12_gram513_run0_eq : (box12112_12_gram365_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_12_gram513_run0 := by decide +kernel

theorem box12112_12_gram513_run : box12112_12_gram365_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_12_gram513_run0 :=
  box12112_12_gram513_run0_eq

def box12112_12_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram513_run0 0 0 2 3 (85651997337152) false).map Grid.toRows)
def box12112_12_gram513_left : Option (Grid 12) := box12112_12_gram513_leftRows.map Grid.ofRows
theorem box12112_12_gram513_left_eq : splitChild? row12112Orientation.signs box12112_12_gram513_run0 0 0 2 3 (85651997337152) false = box12112_12_gram513_left := by decide +kernel

def box12112_12_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram513_run0 0 0 2 3 (85651997337152) true).map Grid.toRows)
def box12112_12_gram513_right : Option (Grid 12) := box12112_12_gram513_rightRows.map Grid.ofRows
theorem box12112_12_gram513_right_eq : splitChild? row12112Orientation.signs box12112_12_gram513_run0 0 0 2 3 (85651997337152) true = box12112_12_gram513_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
