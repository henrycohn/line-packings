module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_16_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206743370393976, 206928088347442)))).map Grid.toRows)
def box12112_16_start : Option (Grid 12) := box12112_16_startRows.map Grid.ofRows
theorem box12112_16_start_eq : (some (angleStart row12112Pattern row12112Cuts (206743370393976, 206928088347442))) = box12112_16_start := by decide +kernel

def box12112_16_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_start.bind (run row12112Orientation.signs 4 0xb387b89740316320))).map Grid.toRows)
def box12112_16_gram0_run0 : Option (Grid 12) := box12112_16_gram0_run0Rows.map Grid.ofRows
theorem box12112_16_gram0_run0_eq : (box12112_16_start.bind (run row12112Orientation.signs 4 0xb387b89740316320)) = box12112_16_gram0_run0 := by decide +kernel

theorem box12112_16_gram0_run : box12112_16_start.bind (run row12112Orientation.signs 4 0xb387b89740316320) = box12112_16_gram0_run0 :=
  box12112_16_gram0_run0_eq

def box12112_16_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_run0 0 0 3 6 (15928677921095) false).map Grid.toRows)
def box12112_16_gram0_left : Option (Grid 12) := box12112_16_gram0_leftRows.map Grid.ofRows
theorem box12112_16_gram0_left_eq : splitChild? row12112Orientation.signs box12112_16_gram0_run0 0 0 3 6 (15928677921095) false = box12112_16_gram0_left := by decide +kernel

def box12112_16_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_run0 0 0 3 6 (15928677921095) true).map Grid.toRows)
def box12112_16_gram0_right : Option (Grid 12) := box12112_16_gram0_rightRows.map Grid.ofRows
theorem box12112_16_gram0_right_eq : splitChild? row12112Orientation.signs box12112_16_gram0_run0 0 0 3 6 (15928677921095) true = box12112_16_gram0_right := by decide +kernel

theorem box12112_16_gram1_run : box12112_16_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram0_left

def box12112_16_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_left 0 0 3 6 (-79571027292078) false).map Grid.toRows)
def box12112_16_gram1_left : Option (Grid 12) := box12112_16_gram1_leftRows.map Grid.ofRows
theorem box12112_16_gram1_left_eq : splitChild? row12112Orientation.signs box12112_16_gram0_left 0 0 3 6 (-79571027292078) false = box12112_16_gram1_left := by decide +kernel

def box12112_16_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_left 0 0 3 6 (-79571027292078) true).map Grid.toRows)
def box12112_16_gram1_right : Option (Grid 12) := box12112_16_gram1_rightRows.map Grid.ofRows
theorem box12112_16_gram1_right_eq : splitChild? row12112Orientation.signs box12112_16_gram0_left 0 0 3 6 (-79571027292078) true = box12112_16_gram1_right := by decide +kernel

theorem box12112_16_gram69_run : box12112_16_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram1_right

def box12112_16_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram1_right 0 0 2 8 (-114579561372767) false).map Grid.toRows)
def box12112_16_gram69_left : Option (Grid 12) := box12112_16_gram69_leftRows.map Grid.ofRows
theorem box12112_16_gram69_left_eq : splitChild? row12112Orientation.signs box12112_16_gram1_right 0 0 2 8 (-114579561372767) false = box12112_16_gram69_left := by decide +kernel

def box12112_16_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram1_right 0 0 2 8 (-114579561372767) true).map Grid.toRows)
def box12112_16_gram69_right : Option (Grid 12) := box12112_16_gram69_rightRows.map Grid.ofRows
theorem box12112_16_gram69_right_eq : splitChild? row12112Orientation.signs box12112_16_gram1_right 0 0 2 8 (-114579561372767) true = box12112_16_gram69_right := by decide +kernel

def box12112_16_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram69_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_16_gram70_run0 : Option (Grid 12) := box12112_16_gram70_run0Rows.map Grid.ofRows
theorem box12112_16_gram70_run0_eq : (box12112_16_gram69_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_16_gram70_run0 := by decide +kernel

theorem box12112_16_gram70_run : box12112_16_gram69_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_16_gram70_run0 :=
  box12112_16_gram70_run0_eq

def box12112_16_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram70_run0 0 0 2 3 (77743248606387) false).map Grid.toRows)
def box12112_16_gram70_left : Option (Grid 12) := box12112_16_gram70_leftRows.map Grid.ofRows
theorem box12112_16_gram70_left_eq : splitChild? row12112Orientation.signs box12112_16_gram70_run0 0 0 2 3 (77743248606387) false = box12112_16_gram70_left := by decide +kernel

def box12112_16_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram70_run0 0 0 2 3 (77743248606387) true).map Grid.toRows)
def box12112_16_gram70_right : Option (Grid 12) := box12112_16_gram70_rightRows.map Grid.ofRows
theorem box12112_16_gram70_right_eq : splitChild? row12112Orientation.signs box12112_16_gram70_run0 0 0 2 3 (77743248606387) true = box12112_16_gram70_right := by decide +kernel

def box12112_16_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram70_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_16_gram71_run0 : Option (Grid 12) := box12112_16_gram71_run0Rows.map Grid.ofRows
theorem box12112_16_gram71_run0_eq : (box12112_16_gram70_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_16_gram71_run0 := by decide +kernel

theorem box12112_16_gram71_run : box12112_16_gram70_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_16_gram71_run0 :=
  box12112_16_gram71_run0_eq

def box12112_16_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram71_run0 0 0 3 6 (-31821174685492) false).map Grid.toRows)
def box12112_16_gram71_left : Option (Grid 12) := box12112_16_gram71_leftRows.map Grid.ofRows
theorem box12112_16_gram71_left_eq : splitChild? row12112Orientation.signs box12112_16_gram71_run0 0 0 3 6 (-31821174685492) false = box12112_16_gram71_left := by decide +kernel

def box12112_16_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram71_run0 0 0 3 6 (-31821174685492) true).map Grid.toRows)
def box12112_16_gram71_right : Option (Grid 12) := box12112_16_gram71_rightRows.map Grid.ofRows
theorem box12112_16_gram71_right_eq : splitChild? row12112Orientation.signs box12112_16_gram71_run0 0 0 3 6 (-31821174685492) true = box12112_16_gram71_right := by decide +kernel

theorem box12112_16_gram72_run : box12112_16_gram71_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram71_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram71_left

def box12112_16_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram71_left 0 0 2 8 (-160753824860105) false).map Grid.toRows)
def box12112_16_gram72_left : Option (Grid 12) := box12112_16_gram72_leftRows.map Grid.ofRows
theorem box12112_16_gram72_left_eq : splitChild? row12112Orientation.signs box12112_16_gram71_left 0 0 2 8 (-160753824860105) false = box12112_16_gram72_left := by decide +kernel

def box12112_16_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram71_left 0 0 2 8 (-160753824860105) true).map Grid.toRows)
def box12112_16_gram72_right : Option (Grid 12) := box12112_16_gram72_rightRows.map Grid.ofRows
theorem box12112_16_gram72_right_eq : splitChild? row12112Orientation.signs box12112_16_gram71_left 0 0 2 8 (-160753824860105) true = box12112_16_gram72_right := by decide +kernel

def box12112_16_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram71_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_16_gram145_run0 : Option (Grid 12) := box12112_16_gram145_run0Rows.map Grid.ofRows
theorem box12112_16_gram145_run0_eq : (box12112_16_gram71_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_16_gram145_run0 := by decide +kernel

theorem box12112_16_gram145_run : box12112_16_gram71_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_16_gram145_run0 :=
  box12112_16_gram145_run0_eq

def box12112_16_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_run0 0 0 2 8 (-160753824860105) false).map Grid.toRows)
def box12112_16_gram145_left : Option (Grid 12) := box12112_16_gram145_leftRows.map Grid.ofRows
theorem box12112_16_gram145_left_eq : splitChild? row12112Orientation.signs box12112_16_gram145_run0 0 0 2 8 (-160753824860105) false = box12112_16_gram145_left := by decide +kernel

def box12112_16_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_run0 0 0 2 8 (-160753824860105) true).map Grid.toRows)
def box12112_16_gram145_right : Option (Grid 12) := box12112_16_gram145_rightRows.map Grid.ofRows
theorem box12112_16_gram145_right_eq : splitChild? row12112Orientation.signs box12112_16_gram145_run0 0 0 2 8 (-160753824860105) true = box12112_16_gram145_right := by decide +kernel

theorem box12112_16_gram179_run : box12112_16_gram145_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram145_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram145_right

def box12112_16_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_right 0 0 2 3 (49987141502239) false).map Grid.toRows)
def box12112_16_gram179_left : Option (Grid 12) := box12112_16_gram179_leftRows.map Grid.ofRows
theorem box12112_16_gram179_left_eq : splitChild? row12112Orientation.signs box12112_16_gram145_right 0 0 2 3 (49987141502239) false = box12112_16_gram179_left := by decide +kernel

def box12112_16_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_right 0 0 2 3 (49987141502239) true).map Grid.toRows)
def box12112_16_gram179_right : Option (Grid 12) := box12112_16_gram179_rightRows.map Grid.ofRows
theorem box12112_16_gram179_right_eq : splitChild? row12112Orientation.signs box12112_16_gram145_right 0 0 2 3 (49987141502239) true = box12112_16_gram179_right := by decide +kernel

def box12112_16_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram179_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_16_gram180_run0 : Option (Grid 12) := box12112_16_gram180_run0Rows.map Grid.ofRows
theorem box12112_16_gram180_run0_eq : (box12112_16_gram179_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_16_gram180_run0 := by decide +kernel

theorem box12112_16_gram180_run : box12112_16_gram179_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_16_gram180_run0 :=
  box12112_16_gram180_run0_eq

def box12112_16_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram180_run0 0 0 3 6 (-7946248382199) false).map Grid.toRows)
def box12112_16_gram180_left : Option (Grid 12) := box12112_16_gram180_leftRows.map Grid.ofRows
theorem box12112_16_gram180_left_eq : splitChild? row12112Orientation.signs box12112_16_gram180_run0 0 0 3 6 (-7946248382199) false = box12112_16_gram180_left := by decide +kernel

def box12112_16_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram180_run0 0 0 3 6 (-7946248382199) true).map Grid.toRows)
def box12112_16_gram180_right : Option (Grid 12) := box12112_16_gram180_rightRows.map Grid.ofRows
theorem box12112_16_gram180_right_eq : splitChild? row12112Orientation.signs box12112_16_gram180_run0 0 0 3 6 (-7946248382199) true = box12112_16_gram180_right := by decide +kernel

theorem box12112_16_gram275_run : box12112_16_gram69_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram69_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram69_right

def box12112_16_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram69_right 0 0 2 3 (87109822106921) false).map Grid.toRows)
def box12112_16_gram275_left : Option (Grid 12) := box12112_16_gram275_leftRows.map Grid.ofRows
theorem box12112_16_gram275_left_eq : splitChild? row12112Orientation.signs box12112_16_gram69_right 0 0 2 3 (87109822106921) false = box12112_16_gram275_left := by decide +kernel

def box12112_16_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram69_right 0 0 2 3 (87109822106921) true).map Grid.toRows)
def box12112_16_gram275_right : Option (Grid 12) := box12112_16_gram275_rightRows.map Grid.ofRows
theorem box12112_16_gram275_right_eq : splitChild? row12112Orientation.signs box12112_16_gram69_right 0 0 2 3 (87109822106921) true = box12112_16_gram275_right := by decide +kernel

def box12112_16_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram275_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_16_gram276_run0 : Option (Grid 12) := box12112_16_gram276_run0Rows.map Grid.ofRows
theorem box12112_16_gram276_run0_eq : (box12112_16_gram275_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_16_gram276_run0 := by decide +kernel

theorem box12112_16_gram276_run : box12112_16_gram275_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_16_gram276_run0 :=
  box12112_16_gram276_run0_eq

def box12112_16_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram276_run0 0 0 3 6 (-31821174685492) false).map Grid.toRows)
def box12112_16_gram276_left : Option (Grid 12) := box12112_16_gram276_leftRows.map Grid.ofRows
theorem box12112_16_gram276_left_eq : splitChild? row12112Orientation.signs box12112_16_gram276_run0 0 0 3 6 (-31821174685492) false = box12112_16_gram276_left := by decide +kernel

def box12112_16_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram276_run0 0 0 3 6 (-31821174685492) true).map Grid.toRows)
def box12112_16_gram276_right : Option (Grid 12) := box12112_16_gram276_rightRows.map Grid.ofRows
theorem box12112_16_gram276_right_eq : splitChild? row12112Orientation.signs box12112_16_gram276_run0 0 0 3 6 (-31821174685492) true = box12112_16_gram276_right := by decide +kernel

def box12112_16_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram276_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_16_gram340_run0 : Option (Grid 12) := box12112_16_gram340_run0Rows.map Grid.ofRows
theorem box12112_16_gram340_run0_eq : (box12112_16_gram276_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_16_gram340_run0 := by decide +kernel

theorem box12112_16_gram340_run : box12112_16_gram276_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_16_gram340_run0 :=
  box12112_16_gram340_run0_eq

def box12112_16_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram340_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
def box12112_16_gram340_left : Option (Grid 12) := box12112_16_gram340_leftRows.map Grid.ofRows
theorem box12112_16_gram340_left_eq : splitChild? row12112Orientation.signs box12112_16_gram340_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram340_left := by decide +kernel

def box12112_16_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram340_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
def box12112_16_gram340_right : Option (Grid 12) := box12112_16_gram340_rightRows.map Grid.ofRows
theorem box12112_16_gram340_right_eq : splitChild? row12112Orientation.signs box12112_16_gram340_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram340_right := by decide +kernel

theorem box12112_16_gram341_run : box12112_16_gram340_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram340_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram340_left

def box12112_16_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram340_left 0 0 2 3 (54670428252506) false).map Grid.toRows)
def box12112_16_gram341_left : Option (Grid 12) := box12112_16_gram341_leftRows.map Grid.ofRows
theorem box12112_16_gram341_left_eq : splitChild? row12112Orientation.signs box12112_16_gram340_left 0 0 2 3 (54670428252506) false = box12112_16_gram341_left := by decide +kernel

def box12112_16_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram340_left 0 0 2 3 (54670428252506) true).map Grid.toRows)
def box12112_16_gram341_right : Option (Grid 12) := box12112_16_gram341_rightRows.map Grid.ofRows
theorem box12112_16_gram341_right_eq : splitChild? row12112Orientation.signs box12112_16_gram340_left 0 0 2 3 (54670428252506) true = box12112_16_gram341_right := by decide +kernel

def box12112_16_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram341_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_16_gram347_run0 : Option (Grid 12) := box12112_16_gram347_run0Rows.map Grid.ofRows
theorem box12112_16_gram347_run0_eq : (box12112_16_gram341_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_16_gram347_run0 := by decide +kernel

theorem box12112_16_gram347_run : box12112_16_gram341_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_16_gram347_run0 :=
  box12112_16_gram347_run0_eq

def box12112_16_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram347_run0 0 0 3 6 (-7946248382199) false).map Grid.toRows)
def box12112_16_gram347_left : Option (Grid 12) := box12112_16_gram347_leftRows.map Grid.ofRows
theorem box12112_16_gram347_left_eq : splitChild? row12112Orientation.signs box12112_16_gram347_run0 0 0 3 6 (-7946248382199) false = box12112_16_gram347_left := by decide +kernel

def box12112_16_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram347_run0 0 0 3 6 (-7946248382199) true).map Grid.toRows)
def box12112_16_gram347_right : Option (Grid 12) := box12112_16_gram347_rightRows.map Grid.ofRows
theorem box12112_16_gram347_right_eq : splitChild? row12112Orientation.signs box12112_16_gram347_run0 0 0 3 6 (-7946248382199) true = box12112_16_gram347_right := by decide +kernel

theorem box12112_16_gram430_run : box12112_16_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram0_right

def box12112_16_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_right 0 0 3 6 (111428383134268) false).map Grid.toRows)
def box12112_16_gram430_left : Option (Grid 12) := box12112_16_gram430_leftRows.map Grid.ofRows
theorem box12112_16_gram430_left_eq : splitChild? row12112Orientation.signs box12112_16_gram0_right 0 0 3 6 (111428383134268) false = box12112_16_gram430_left := by decide +kernel

def box12112_16_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram0_right 0 0 3 6 (111428383134268) true).map Grid.toRows)
def box12112_16_gram430_right : Option (Grid 12) := box12112_16_gram430_rightRows.map Grid.ofRows
theorem box12112_16_gram430_right_eq : splitChild? row12112Orientation.signs box12112_16_gram0_right 0 0 3 6 (111428383134268) true = box12112_16_gram430_right := by decide +kernel

theorem box12112_16_gram431_run : box12112_16_gram430_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram430_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram430_left

def box12112_16_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram430_left 0 0 2 8 (-114579561372767) false).map Grid.toRows)
def box12112_16_gram431_left : Option (Grid 12) := box12112_16_gram431_leftRows.map Grid.ofRows
theorem box12112_16_gram431_left_eq : splitChild? row12112Orientation.signs box12112_16_gram430_left 0 0 2 8 (-114579561372767) false = box12112_16_gram431_left := by decide +kernel

def box12112_16_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram430_left 0 0 2 8 (-114579561372767) true).map Grid.toRows)
def box12112_16_gram431_right : Option (Grid 12) := box12112_16_gram431_rightRows.map Grid.ofRows
theorem box12112_16_gram431_right_eq : splitChild? row12112Orientation.signs box12112_16_gram430_left 0 0 2 8 (-114579561372767) true = box12112_16_gram431_right := by decide +kernel

def box12112_16_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram431_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_16_gram432_run0 : Option (Grid 12) := box12112_16_gram432_run0Rows.map Grid.ofRows
theorem box12112_16_gram432_run0_eq : (box12112_16_gram431_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_16_gram432_run0 := by decide +kernel

theorem box12112_16_gram432_run : box12112_16_gram431_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_16_gram432_run0 :=
  box12112_16_gram432_run0_eq

def box12112_16_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram432_run0 0 0 2 3 (77743248606387) false).map Grid.toRows)
def box12112_16_gram432_left : Option (Grid 12) := box12112_16_gram432_leftRows.map Grid.ofRows
theorem box12112_16_gram432_left_eq : splitChild? row12112Orientation.signs box12112_16_gram432_run0 0 0 2 3 (77743248606387) false = box12112_16_gram432_left := by decide +kernel

def box12112_16_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram432_run0 0 0 2 3 (77743248606387) true).map Grid.toRows)
def box12112_16_gram432_right : Option (Grid 12) := box12112_16_gram432_rightRows.map Grid.ofRows
theorem box12112_16_gram432_right_eq : splitChild? row12112Orientation.signs box12112_16_gram432_run0 0 0 2 3 (77743248606387) true = box12112_16_gram432_right := by decide +kernel

theorem box12112_16_gram433_run : box12112_16_gram432_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram432_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram432_left

def box12112_16_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram432_left 0 0 3 6 (63678530527681) false).map Grid.toRows)
def box12112_16_gram433_left : Option (Grid 12) := box12112_16_gram433_leftRows.map Grid.ofRows
theorem box12112_16_gram433_left_eq : splitChild? row12112Orientation.signs box12112_16_gram432_left 0 0 3 6 (63678530527681) false = box12112_16_gram433_left := by decide +kernel

def box12112_16_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram432_left 0 0 3 6 (63678530527681) true).map Grid.toRows)
def box12112_16_gram433_right : Option (Grid 12) := box12112_16_gram433_rightRows.map Grid.ofRows
theorem box12112_16_gram433_right_eq : splitChild? row12112Orientation.signs box12112_16_gram432_left 0 0 3 6 (63678530527681) true = box12112_16_gram433_right := by decide +kernel

def box12112_16_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram433_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_16_gram434_run0 : Option (Grid 12) := box12112_16_gram434_run0Rows.map Grid.ofRows
theorem box12112_16_gram434_run0_eq : (box12112_16_gram433_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_16_gram434_run0 := by decide +kernel

theorem box12112_16_gram434_run : box12112_16_gram433_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_16_gram434_run0 :=
  box12112_16_gram434_run0_eq

def box12112_16_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram434_run0 0 0 2 8 (-160753824860105) false).map Grid.toRows)
def box12112_16_gram434_left : Option (Grid 12) := box12112_16_gram434_leftRows.map Grid.ofRows
theorem box12112_16_gram434_left_eq : splitChild? row12112Orientation.signs box12112_16_gram434_run0 0 0 2 8 (-160753824860105) false = box12112_16_gram434_left := by decide +kernel

def box12112_16_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram434_run0 0 0 2 8 (-160753824860105) true).map Grid.toRows)
def box12112_16_gram434_right : Option (Grid 12) := box12112_16_gram434_rightRows.map Grid.ofRows
theorem box12112_16_gram434_right_eq : splitChild? row12112Orientation.signs box12112_16_gram434_run0 0 0 2 8 (-160753824860105) true = box12112_16_gram434_right := by decide +kernel

theorem box12112_16_gram458_run : box12112_16_gram434_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram434_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram434_right

def box12112_16_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram434_right 0 0 2 3 (49987141502239) false).map Grid.toRows)
def box12112_16_gram458_left : Option (Grid 12) := box12112_16_gram458_leftRows.map Grid.ofRows
theorem box12112_16_gram458_left_eq : splitChild? row12112Orientation.signs box12112_16_gram434_right 0 0 2 3 (49987141502239) false = box12112_16_gram458_left := by decide +kernel

def box12112_16_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram434_right 0 0 2 3 (49987141502239) true).map Grid.toRows)
def box12112_16_gram458_right : Option (Grid 12) := box12112_16_gram458_rightRows.map Grid.ofRows
theorem box12112_16_gram458_right_eq : splitChild? row12112Orientation.signs box12112_16_gram434_right 0 0 2 3 (49987141502239) true = box12112_16_gram458_right := by decide +kernel

def box12112_16_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram458_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_16_gram496_run0 : Option (Grid 12) := box12112_16_gram496_run0Rows.map Grid.ofRows
theorem box12112_16_gram496_run0_eq : (box12112_16_gram458_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_16_gram496_run0 := by decide +kernel

theorem box12112_16_gram496_run : box12112_16_gram458_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_16_gram496_run0 :=
  box12112_16_gram496_run0_eq

def box12112_16_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram496_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
def box12112_16_gram496_left : Option (Grid 12) := box12112_16_gram496_leftRows.map Grid.ofRows
theorem box12112_16_gram496_left_eq : splitChild? row12112Orientation.signs box12112_16_gram496_run0 0 0 3 6 (39803604224388) false = box12112_16_gram496_left := by decide +kernel

def box12112_16_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram496_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
def box12112_16_gram496_right : Option (Grid 12) := box12112_16_gram496_rightRows.map Grid.ofRows
theorem box12112_16_gram496_right_eq : splitChild? row12112Orientation.signs box12112_16_gram496_run0 0 0 3 6 (39803604224388) true = box12112_16_gram496_right := by decide +kernel

def box12112_16_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram433_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_16_gram539_run0 : Option (Grid 12) := box12112_16_gram539_run0Rows.map Grid.ofRows
theorem box12112_16_gram539_run0_eq : (box12112_16_gram433_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_16_gram539_run0 := by decide +kernel

theorem box12112_16_gram539_run : box12112_16_gram433_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_16_gram539_run0 :=
  box12112_16_gram539_run0_eq

def box12112_16_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram539_run0 0 0 2 8 (-160753824860105) false).map Grid.toRows)
def box12112_16_gram539_left : Option (Grid 12) := box12112_16_gram539_leftRows.map Grid.ofRows
theorem box12112_16_gram539_left_eq : splitChild? row12112Orientation.signs box12112_16_gram539_run0 0 0 2 8 (-160753824860105) false = box12112_16_gram539_left := by decide +kernel

def box12112_16_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram539_run0 0 0 2 8 (-160753824860105) true).map Grid.toRows)
def box12112_16_gram539_right : Option (Grid 12) := box12112_16_gram539_rightRows.map Grid.ofRows
theorem box12112_16_gram539_right_eq : splitChild? row12112Orientation.signs box12112_16_gram539_run0 0 0 2 8 (-160753824860105) true = box12112_16_gram539_right := by decide +kernel

def box12112_16_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram431_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_16_gram601_run0 : Option (Grid 12) := box12112_16_gram601_run0Rows.map Grid.ofRows
theorem box12112_16_gram601_run0_eq : (box12112_16_gram431_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_16_gram601_run0 := by decide +kernel

theorem box12112_16_gram601_run : box12112_16_gram431_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_16_gram601_run0 :=
  box12112_16_gram601_run0_eq

def box12112_16_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram601_run0 0 0 2 3 (87278404321261) false).map Grid.toRows)
def box12112_16_gram601_left : Option (Grid 12) := box12112_16_gram601_leftRows.map Grid.ofRows
theorem box12112_16_gram601_left_eq : splitChild? row12112Orientation.signs box12112_16_gram601_run0 0 0 2 3 (87278404321261) false = box12112_16_gram601_left := by decide +kernel

def box12112_16_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram601_run0 0 0 2 3 (87278404321261) true).map Grid.toRows)
def box12112_16_gram601_right : Option (Grid 12) := box12112_16_gram601_rightRows.map Grid.ofRows
theorem box12112_16_gram601_right_eq : splitChild? row12112Orientation.signs box12112_16_gram601_run0 0 0 2 3 (87278404321261) true = box12112_16_gram601_right := by decide +kernel

theorem box12112_16_gram602_run : box12112_16_gram601_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram601_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram601_left

def box12112_16_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram601_left 0 0 3 6 (63678530527681) false).map Grid.toRows)
def box12112_16_gram602_left : Option (Grid 12) := box12112_16_gram602_leftRows.map Grid.ofRows
theorem box12112_16_gram602_left_eq : splitChild? row12112Orientation.signs box12112_16_gram601_left 0 0 3 6 (63678530527681) false = box12112_16_gram602_left := by decide +kernel

def box12112_16_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram601_left 0 0 3 6 (63678530527681) true).map Grid.toRows)
def box12112_16_gram602_right : Option (Grid 12) := box12112_16_gram602_rightRows.map Grid.ofRows
theorem box12112_16_gram602_right_eq : splitChild? row12112Orientation.signs box12112_16_gram601_left 0 0 3 6 (63678530527681) true = box12112_16_gram602_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
