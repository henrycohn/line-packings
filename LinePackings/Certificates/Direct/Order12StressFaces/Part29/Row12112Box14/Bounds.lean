module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206373934487043, 206558652440509)))).map Grid.toRows)
def box12112_14_start : Option (Grid 12) := box12112_14_startRows.map Grid.ofRows
theorem box12112_14_start_eq : (some (angleStart row12112Pattern row12112Cuts (206373934487043, 206558652440509))) = box12112_14_start := by decide +kernel

def box12112_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_14_gram0_run0 : Option (Grid 12) := box12112_14_gram0_run0Rows.map Grid.ofRows
theorem box12112_14_gram0_run0_eq : (box12112_14_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_14_gram0_run0 := by decide +kernel

theorem box12112_14_gram0_run : box12112_14_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_14_gram0_run0 :=
  box12112_14_gram0_run0_eq

def box12112_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_run0 0 0 3 6 (15105840924266) false).map Grid.toRows)
def box12112_14_gram0_left : Option (Grid 12) := box12112_14_gram0_leftRows.map Grid.ofRows
theorem box12112_14_gram0_left_eq : splitChild? row12112Orientation.signs box12112_14_gram0_run0 0 0 3 6 (15105840924266) false = box12112_14_gram0_left := by decide +kernel

def box12112_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_run0 0 0 3 6 (15105840924266) true).map Grid.toRows)
def box12112_14_gram0_right : Option (Grid 12) := box12112_14_gram0_rightRows.map Grid.ofRows
theorem box12112_14_gram0_right_eq : splitChild? row12112Orientation.signs box12112_14_gram0_run0 0 0 3 6 (15105840924266) true = box12112_14_gram0_right := by decide +kernel

theorem box12112_14_gram1_run : box12112_14_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram0_left

def box12112_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_left 0 0 3 6 (-80620564833855) false).map Grid.toRows)
def box12112_14_gram1_left : Option (Grid 12) := box12112_14_gram1_leftRows.map Grid.ofRows
theorem box12112_14_gram1_left_eq : splitChild? row12112Orientation.signs box12112_14_gram0_left 0 0 3 6 (-80620564833855) false = box12112_14_gram1_left := by decide +kernel

def box12112_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_left 0 0 3 6 (-80620564833855) true).map Grid.toRows)
def box12112_14_gram1_right : Option (Grid 12) := box12112_14_gram1_rightRows.map Grid.ofRows
theorem box12112_14_gram1_right_eq : splitChild? row12112Orientation.signs box12112_14_gram0_left 0 0 3 6 (-80620564833855) true = box12112_14_gram1_right := by decide +kernel

theorem box12112_14_gram65_run : box12112_14_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram1_right

def box12112_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram1_right 0 0 2 8 (-113852626956645) false).map Grid.toRows)
def box12112_14_gram65_left : Option (Grid 12) := box12112_14_gram65_leftRows.map Grid.ofRows
theorem box12112_14_gram65_left_eq : splitChild? row12112Orientation.signs box12112_14_gram1_right 0 0 2 8 (-113852626956645) false = box12112_14_gram65_left := by decide +kernel

def box12112_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram1_right 0 0 2 8 (-113852626956645) true).map Grid.toRows)
def box12112_14_gram65_right : Option (Grid 12) := box12112_14_gram65_rightRows.map Grid.ofRows
theorem box12112_14_gram65_right_eq : splitChild? row12112Orientation.signs box12112_14_gram1_right 0 0 2 8 (-113852626956645) true = box12112_14_gram65_right := by decide +kernel

def box12112_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram65_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_14_gram66_run0 : Option (Grid 12) := box12112_14_gram66_run0Rows.map Grid.ofRows
theorem box12112_14_gram66_run0_eq : (box12112_14_gram65_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_14_gram66_run0 := by decide +kernel

theorem box12112_14_gram66_run : box12112_14_gram65_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_14_gram66_run0 :=
  box12112_14_gram66_run0_eq

def box12112_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram66_run0 0 0 2 3 (77708456753364) false).map Grid.toRows)
def box12112_14_gram66_left : Option (Grid 12) := box12112_14_gram66_leftRows.map Grid.ofRows
theorem box12112_14_gram66_left_eq : splitChild? row12112Orientation.signs box12112_14_gram66_run0 0 0 2 3 (77708456753364) false = box12112_14_gram66_left := by decide +kernel

def box12112_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram66_run0 0 0 2 3 (77708456753364) true).map Grid.toRows)
def box12112_14_gram66_right : Option (Grid 12) := box12112_14_gram66_rightRows.map Grid.ofRows
theorem box12112_14_gram66_right_eq : splitChild? row12112Orientation.signs box12112_14_gram66_run0 0 0 2 3 (77708456753364) true = box12112_14_gram66_right := by decide +kernel

def box12112_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram66_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_14_gram67_run0 : Option (Grid 12) := box12112_14_gram67_run0Rows.map Grid.ofRows
theorem box12112_14_gram67_run0_eq : (box12112_14_gram66_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_14_gram67_run0 := by decide +kernel

theorem box12112_14_gram67_run : box12112_14_gram66_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_14_gram67_run0 :=
  box12112_14_gram67_run0_eq

def box12112_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram67_run0 0 0 3 6 (-32757361954795) false).map Grid.toRows)
def box12112_14_gram67_left : Option (Grid 12) := box12112_14_gram67_leftRows.map Grid.ofRows
theorem box12112_14_gram67_left_eq : splitChild? row12112Orientation.signs box12112_14_gram67_run0 0 0 3 6 (-32757361954795) false = box12112_14_gram67_left := by decide +kernel

def box12112_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram67_run0 0 0 3 6 (-32757361954795) true).map Grid.toRows)
def box12112_14_gram67_right : Option (Grid 12) := box12112_14_gram67_rightRows.map Grid.ofRows
theorem box12112_14_gram67_right_eq : splitChild? row12112Orientation.signs box12112_14_gram67_run0 0 0 3 6 (-32757361954795) true = box12112_14_gram67_right := by decide +kernel

def box12112_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram67_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
def box12112_14_gram68_run0 : Option (Grid 12) := box12112_14_gram68_run0Rows.map Grid.ofRows
theorem box12112_14_gram68_run0_eq : (box12112_14_gram67_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_14_gram68_run0 := by decide +kernel

theorem box12112_14_gram68_run : box12112_14_gram67_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_14_gram68_run0 :=
  box12112_14_gram68_run0_eq

def box12112_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_run0 0 0 2 8 (-160205639698577) false).map Grid.toRows)
def box12112_14_gram68_left : Option (Grid 12) := box12112_14_gram68_leftRows.map Grid.ofRows
theorem box12112_14_gram68_left_eq : splitChild? row12112Orientation.signs box12112_14_gram68_run0 0 0 2 8 (-160205639698577) false = box12112_14_gram68_left := by decide +kernel

def box12112_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_run0 0 0 2 8 (-160205639698577) true).map Grid.toRows)
def box12112_14_gram68_right : Option (Grid 12) := box12112_14_gram68_rightRows.map Grid.ofRows
theorem box12112_14_gram68_right_eq : splitChild? row12112Orientation.signs box12112_14_gram68_run0 0 0 2 8 (-160205639698577) true = box12112_14_gram68_right := by decide +kernel

def box12112_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram67_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_14_gram139_run0 : Option (Grid 12) := box12112_14_gram139_run0Rows.map Grid.ofRows
theorem box12112_14_gram139_run0_eq : (box12112_14_gram67_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_14_gram139_run0 := by decide +kernel

theorem box12112_14_gram139_run : box12112_14_gram67_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_14_gram139_run0 :=
  box12112_14_gram139_run0_eq

def box12112_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_run0 0 0 2 8 (-160205639698577) false).map Grid.toRows)
def box12112_14_gram139_left : Option (Grid 12) := box12112_14_gram139_leftRows.map Grid.ofRows
theorem box12112_14_gram139_left_eq : splitChild? row12112Orientation.signs box12112_14_gram139_run0 0 0 2 8 (-160205639698577) false = box12112_14_gram139_left := by decide +kernel

def box12112_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_run0 0 0 2 8 (-160205639698577) true).map Grid.toRows)
def box12112_14_gram139_right : Option (Grid 12) := box12112_14_gram139_rightRows.map Grid.ofRows
theorem box12112_14_gram139_right_eq : splitChild? row12112Orientation.signs box12112_14_gram139_run0 0 0 2 8 (-160205639698577) true = box12112_14_gram139_right := by decide +kernel

theorem box12112_14_gram173_run : box12112_14_gram139_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram139_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram139_right

def box12112_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_right 0 0 2 3 (49427529113072) false).map Grid.toRows)
def box12112_14_gram173_left : Option (Grid 12) := box12112_14_gram173_leftRows.map Grid.ofRows
theorem box12112_14_gram173_left_eq : splitChild? row12112Orientation.signs box12112_14_gram139_right 0 0 2 3 (49427529113072) false = box12112_14_gram173_left := by decide +kernel

def box12112_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_right 0 0 2 3 (49427529113072) true).map Grid.toRows)
def box12112_14_gram173_right : Option (Grid 12) := box12112_14_gram173_rightRows.map Grid.ofRows
theorem box12112_14_gram173_right_eq : splitChild? row12112Orientation.signs box12112_14_gram139_right 0 0 2 3 (49427529113072) true = box12112_14_gram173_right := by decide +kernel

def box12112_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram173_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_14_gram174_run0 : Option (Grid 12) := box12112_14_gram174_run0Rows.map Grid.ofRows
theorem box12112_14_gram174_run0_eq : (box12112_14_gram173_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_14_gram174_run0 := by decide +kernel

theorem box12112_14_gram174_run : box12112_14_gram173_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_14_gram174_run0 :=
  box12112_14_gram174_run0_eq

def box12112_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram174_run0 0 0 3 6 (-8825760515265) false).map Grid.toRows)
def box12112_14_gram174_left : Option (Grid 12) := box12112_14_gram174_leftRows.map Grid.ofRows
theorem box12112_14_gram174_left_eq : splitChild? row12112Orientation.signs box12112_14_gram174_run0 0 0 3 6 (-8825760515265) false = box12112_14_gram174_left := by decide +kernel

def box12112_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram174_run0 0 0 3 6 (-8825760515265) true).map Grid.toRows)
def box12112_14_gram174_right : Option (Grid 12) := box12112_14_gram174_rightRows.map Grid.ofRows
theorem box12112_14_gram174_right_eq : splitChild? row12112Orientation.signs box12112_14_gram174_run0 0 0 3 6 (-8825760515265) true = box12112_14_gram174_right := by decide +kernel

theorem box12112_14_gram255_run : box12112_14_gram65_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram65_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram65_right

def box12112_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram65_right 0 0 2 3 (86296376466024) false).map Grid.toRows)
def box12112_14_gram255_left : Option (Grid 12) := box12112_14_gram255_leftRows.map Grid.ofRows
theorem box12112_14_gram255_left_eq : splitChild? row12112Orientation.signs box12112_14_gram65_right 0 0 2 3 (86296376466024) false = box12112_14_gram255_left := by decide +kernel

def box12112_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram65_right 0 0 2 3 (86296376466024) true).map Grid.toRows)
def box12112_14_gram255_right : Option (Grid 12) := box12112_14_gram255_rightRows.map Grid.ofRows
theorem box12112_14_gram255_right_eq : splitChild? row12112Orientation.signs box12112_14_gram65_right 0 0 2 3 (86296376466024) true = box12112_14_gram255_right := by decide +kernel

def box12112_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram255_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_14_gram256_run0 : Option (Grid 12) := box12112_14_gram256_run0Rows.map Grid.ofRows
theorem box12112_14_gram256_run0_eq : (box12112_14_gram255_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_14_gram256_run0 := by decide +kernel

theorem box12112_14_gram256_run : box12112_14_gram255_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_14_gram256_run0 :=
  box12112_14_gram256_run0_eq

def box12112_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram256_run0 0 0 3 6 (-32757361954795) false).map Grid.toRows)
def box12112_14_gram256_left : Option (Grid 12) := box12112_14_gram256_leftRows.map Grid.ofRows
theorem box12112_14_gram256_left_eq : splitChild? row12112Orientation.signs box12112_14_gram256_run0 0 0 3 6 (-32757361954795) false = box12112_14_gram256_left := by decide +kernel

def box12112_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram256_run0 0 0 3 6 (-32757361954795) true).map Grid.toRows)
def box12112_14_gram256_right : Option (Grid 12) := box12112_14_gram256_rightRows.map Grid.ofRows
theorem box12112_14_gram256_right_eq : splitChild? row12112Orientation.signs box12112_14_gram256_run0 0 0 3 6 (-32757361954795) true = box12112_14_gram256_right := by decide +kernel

def box12112_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram256_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_14_gram314_run0 : Option (Grid 12) := box12112_14_gram314_run0Rows.map Grid.ofRows
theorem box12112_14_gram314_run0_eq : (box12112_14_gram256_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_14_gram314_run0 := by decide +kernel

theorem box12112_14_gram314_run : box12112_14_gram256_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_14_gram314_run0 :=
  box12112_14_gram314_run0_eq

def box12112_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram314_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
def box12112_14_gram314_left : Option (Grid 12) := box12112_14_gram314_leftRows.map Grid.ofRows
theorem box12112_14_gram314_left_eq : splitChild? row12112Orientation.signs box12112_14_gram314_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram314_left := by decide +kernel

def box12112_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram314_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
def box12112_14_gram314_right : Option (Grid 12) := box12112_14_gram314_rightRows.map Grid.ofRows
theorem box12112_14_gram314_right_eq : splitChild? row12112Orientation.signs box12112_14_gram314_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram314_right := by decide +kernel

theorem box12112_14_gram315_run : box12112_14_gram314_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram314_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram314_left

def box12112_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram314_left 0 0 2 3 (53721488969402) false).map Grid.toRows)
def box12112_14_gram315_left : Option (Grid 12) := box12112_14_gram315_leftRows.map Grid.ofRows
theorem box12112_14_gram315_left_eq : splitChild? row12112Orientation.signs box12112_14_gram314_left 0 0 2 3 (53721488969402) false = box12112_14_gram315_left := by decide +kernel

def box12112_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram314_left 0 0 2 3 (53721488969402) true).map Grid.toRows)
def box12112_14_gram315_right : Option (Grid 12) := box12112_14_gram315_rightRows.map Grid.ofRows
theorem box12112_14_gram315_right_eq : splitChild? row12112Orientation.signs box12112_14_gram314_left 0 0 2 3 (53721488969402) true = box12112_14_gram315_right := by decide +kernel

theorem box12112_14_gram400_run : box12112_14_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram0_right

def box12112_14_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_right 0 0 3 6 (110832246682387) false).map Grid.toRows)
def box12112_14_gram400_left : Option (Grid 12) := box12112_14_gram400_leftRows.map Grid.ofRows
theorem box12112_14_gram400_left_eq : splitChild? row12112Orientation.signs box12112_14_gram0_right 0 0 3 6 (110832246682387) false = box12112_14_gram400_left := by decide +kernel

def box12112_14_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram0_right 0 0 3 6 (110832246682387) true).map Grid.toRows)
def box12112_14_gram400_right : Option (Grid 12) := box12112_14_gram400_rightRows.map Grid.ofRows
theorem box12112_14_gram400_right_eq : splitChild? row12112Orientation.signs box12112_14_gram0_right 0 0 3 6 (110832246682387) true = box12112_14_gram400_right := by decide +kernel

theorem box12112_14_gram401_run : box12112_14_gram400_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram400_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram400_left

def box12112_14_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram400_left 0 0 2 8 (-113852626956645) false).map Grid.toRows)
def box12112_14_gram401_left : Option (Grid 12) := box12112_14_gram401_leftRows.map Grid.ofRows
theorem box12112_14_gram401_left_eq : splitChild? row12112Orientation.signs box12112_14_gram400_left 0 0 2 8 (-113852626956645) false = box12112_14_gram401_left := by decide +kernel

def box12112_14_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram400_left 0 0 2 8 (-113852626956645) true).map Grid.toRows)
def box12112_14_gram401_right : Option (Grid 12) := box12112_14_gram401_rightRows.map Grid.ofRows
theorem box12112_14_gram401_right_eq : splitChild? row12112Orientation.signs box12112_14_gram400_left 0 0 2 8 (-113852626956645) true = box12112_14_gram401_right := by decide +kernel

def box12112_14_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram401_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_14_gram402_run0 : Option (Grid 12) := box12112_14_gram402_run0Rows.map Grid.ofRows
theorem box12112_14_gram402_run0_eq : (box12112_14_gram401_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_14_gram402_run0 := by decide +kernel

theorem box12112_14_gram402_run : box12112_14_gram401_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_14_gram402_run0 :=
  box12112_14_gram402_run0_eq

def box12112_14_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram402_run0 0 0 2 3 (77708456753364) false).map Grid.toRows)
def box12112_14_gram402_left : Option (Grid 12) := box12112_14_gram402_leftRows.map Grid.ofRows
theorem box12112_14_gram402_left_eq : splitChild? row12112Orientation.signs box12112_14_gram402_run0 0 0 2 3 (77708456753364) false = box12112_14_gram402_left := by decide +kernel

def box12112_14_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram402_run0 0 0 2 3 (77708456753364) true).map Grid.toRows)
def box12112_14_gram402_right : Option (Grid 12) := box12112_14_gram402_rightRows.map Grid.ofRows
theorem box12112_14_gram402_right_eq : splitChild? row12112Orientation.signs box12112_14_gram402_run0 0 0 2 3 (77708456753364) true = box12112_14_gram402_right := by decide +kernel

theorem box12112_14_gram403_run : box12112_14_gram402_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram402_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram402_left

def box12112_14_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram402_left 0 0 3 6 (62969043803326) false).map Grid.toRows)
def box12112_14_gram403_left : Option (Grid 12) := box12112_14_gram403_leftRows.map Grid.ofRows
theorem box12112_14_gram403_left_eq : splitChild? row12112Orientation.signs box12112_14_gram402_left 0 0 3 6 (62969043803326) false = box12112_14_gram403_left := by decide +kernel

def box12112_14_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram402_left 0 0 3 6 (62969043803326) true).map Grid.toRows)
def box12112_14_gram403_right : Option (Grid 12) := box12112_14_gram403_rightRows.map Grid.ofRows
theorem box12112_14_gram403_right_eq : splitChild? row12112Orientation.signs box12112_14_gram402_left 0 0 3 6 (62969043803326) true = box12112_14_gram403_right := by decide +kernel

def box12112_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram403_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_14_gram404_run0 : Option (Grid 12) := box12112_14_gram404_run0Rows.map Grid.ofRows
theorem box12112_14_gram404_run0_eq : (box12112_14_gram403_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_14_gram404_run0 := by decide +kernel

theorem box12112_14_gram404_run : box12112_14_gram403_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_14_gram404_run0 :=
  box12112_14_gram404_run0_eq

def box12112_14_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram404_run0 0 0 2 8 (-160205639698577) false).map Grid.toRows)
def box12112_14_gram404_left : Option (Grid 12) := box12112_14_gram404_leftRows.map Grid.ofRows
theorem box12112_14_gram404_left_eq : splitChild? row12112Orientation.signs box12112_14_gram404_run0 0 0 2 8 (-160205639698577) false = box12112_14_gram404_left := by decide +kernel

def box12112_14_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram404_run0 0 0 2 8 (-160205639698577) true).map Grid.toRows)
def box12112_14_gram404_right : Option (Grid 12) := box12112_14_gram404_rightRows.map Grid.ofRows
theorem box12112_14_gram404_right_eq : splitChild? row12112Orientation.signs box12112_14_gram404_run0 0 0 2 8 (-160205639698577) true = box12112_14_gram404_right := by decide +kernel

theorem box12112_14_gram428_run : box12112_14_gram404_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram404_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram404_right

def box12112_14_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram404_right 0 0 2 3 (49427529113072) false).map Grid.toRows)
def box12112_14_gram428_left : Option (Grid 12) := box12112_14_gram428_leftRows.map Grid.ofRows
theorem box12112_14_gram428_left_eq : splitChild? row12112Orientation.signs box12112_14_gram404_right 0 0 2 3 (49427529113072) false = box12112_14_gram428_left := by decide +kernel

def box12112_14_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram404_right 0 0 2 3 (49427529113072) true).map Grid.toRows)
def box12112_14_gram428_right : Option (Grid 12) := box12112_14_gram428_rightRows.map Grid.ofRows
theorem box12112_14_gram428_right_eq : splitChild? row12112Orientation.signs box12112_14_gram404_right 0 0 2 3 (49427529113072) true = box12112_14_gram428_right := by decide +kernel

def box12112_14_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram403_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_14_gram493_run0 : Option (Grid 12) := box12112_14_gram493_run0Rows.map Grid.ofRows
theorem box12112_14_gram493_run0_eq : (box12112_14_gram403_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_14_gram493_run0 := by decide +kernel

theorem box12112_14_gram493_run : box12112_14_gram403_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_14_gram493_run0 :=
  box12112_14_gram493_run0_eq

def box12112_14_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram493_run0 0 0 2 8 (-160205639698577) false).map Grid.toRows)
def box12112_14_gram493_left : Option (Grid 12) := box12112_14_gram493_leftRows.map Grid.ofRows
theorem box12112_14_gram493_left_eq : splitChild? row12112Orientation.signs box12112_14_gram493_run0 0 0 2 8 (-160205639698577) false = box12112_14_gram493_left := by decide +kernel

def box12112_14_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram493_run0 0 0 2 8 (-160205639698577) true).map Grid.toRows)
def box12112_14_gram493_right : Option (Grid 12) := box12112_14_gram493_rightRows.map Grid.ofRows
theorem box12112_14_gram493_right_eq : splitChild? row12112Orientation.signs box12112_14_gram493_run0 0 0 2 8 (-160205639698577) true = box12112_14_gram493_right := by decide +kernel

def box12112_14_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram401_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_14_gram553_run0 : Option (Grid 12) := box12112_14_gram553_run0Rows.map Grid.ofRows
theorem box12112_14_gram553_run0_eq : (box12112_14_gram401_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_14_gram553_run0 := by decide +kernel

theorem box12112_14_gram553_run : box12112_14_gram401_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_14_gram553_run0 :=
  box12112_14_gram553_run0_eq

def box12112_14_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram553_run0 0 0 2 3 (86464473139686) false).map Grid.toRows)
def box12112_14_gram553_left : Option (Grid 12) := box12112_14_gram553_leftRows.map Grid.ofRows
theorem box12112_14_gram553_left_eq : splitChild? row12112Orientation.signs box12112_14_gram553_run0 0 0 2 3 (86464473139686) false = box12112_14_gram553_left := by decide +kernel

def box12112_14_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram553_run0 0 0 2 3 (86464473139686) true).map Grid.toRows)
def box12112_14_gram553_right : Option (Grid 12) := box12112_14_gram553_rightRows.map Grid.ofRows
theorem box12112_14_gram553_right_eq : splitChild? row12112Orientation.signs box12112_14_gram553_run0 0 0 2 3 (86464473139686) true = box12112_14_gram553_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
