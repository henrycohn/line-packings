module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_19_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (207297524254374, 207482242207841)))).map Grid.toRows)
def box12112_19_start : Option (Grid 12) := box12112_19_startRows.map Grid.ofRows
theorem box12112_19_start_eq : (some (angleStart row12112Pattern row12112Cuts (207297524254374, 207482242207841))) = box12112_19_start := by decide +kernel

def box12112_19_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_19_gram0_run0 : Option (Grid 12) := box12112_19_gram0_run0Rows.map Grid.ofRows
theorem box12112_19_gram0_run0_eq : (box12112_19_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_19_gram0_run0 := by decide +kernel

theorem box12112_19_gram0_run : box12112_19_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_19_gram0_run0 :=
  box12112_19_gram0_run0_eq

def box12112_19_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_run0 0 0 3 6 (17170944144063) false).map Grid.toRows)
def box12112_19_gram0_left : Option (Grid 12) := box12112_19_gram0_leftRows.map Grid.ofRows
theorem box12112_19_gram0_left_eq : splitChild? row12112Orientation.signs box12112_19_gram0_run0 0 0 3 6 (17170944144063) false = box12112_19_gram0_left := by decide +kernel

def box12112_19_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_run0 0 0 3 6 (17170944144063) true).map Grid.toRows)
def box12112_19_gram0_right : Option (Grid 12) := box12112_19_gram0_rightRows.map Grid.ofRows
theorem box12112_19_gram0_right_eq : splitChild? row12112Orientation.signs box12112_19_gram0_run0 0 0 3 6 (17170944144063) true = box12112_19_gram0_right := by decide +kernel

theorem box12112_19_gram1_run : box12112_19_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram0_left

def box12112_19_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_left 0 0 3 6 (-77984704887826) false).map Grid.toRows)
def box12112_19_gram1_left : Option (Grid 12) := box12112_19_gram1_leftRows.map Grid.ofRows
theorem box12112_19_gram1_left_eq : splitChild? row12112Orientation.signs box12112_19_gram0_left 0 0 3 6 (-77984704887826) false = box12112_19_gram1_left := by decide +kernel

def box12112_19_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_left 0 0 3 6 (-77984704887826) true).map Grid.toRows)
def box12112_19_gram1_right : Option (Grid 12) := box12112_19_gram1_rightRows.map Grid.ofRows
theorem box12112_19_gram1_right_eq : splitChild? row12112Orientation.signs box12112_19_gram0_left 0 0 3 6 (-77984704887826) true = box12112_19_gram1_right := by decide +kernel

theorem box12112_19_gram69_run : box12112_19_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram1_right

def box12112_19_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram1_right 0 0 2 8 (-115671781314305) false).map Grid.toRows)
def box12112_19_gram69_left : Option (Grid 12) := box12112_19_gram69_leftRows.map Grid.ofRows
theorem box12112_19_gram69_left_eq : splitChild? row12112Orientation.signs box12112_19_gram1_right 0 0 2 8 (-115671781314305) false = box12112_19_gram69_left := by decide +kernel

def box12112_19_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram1_right 0 0 2 8 (-115671781314305) true).map Grid.toRows)
def box12112_19_gram69_right : Option (Grid 12) := box12112_19_gram69_rightRows.map Grid.ofRows
theorem box12112_19_gram69_right_eq : splitChild? row12112Orientation.signs box12112_19_gram1_right 0 0 2 8 (-115671781314305) true = box12112_19_gram69_right := by decide +kernel

def box12112_19_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram69_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_19_gram70_run0 : Option (Grid 12) := box12112_19_gram70_run0Rows.map Grid.ofRows
theorem box12112_19_gram70_run0_eq : (box12112_19_gram69_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_19_gram70_run0 := by decide +kernel

theorem box12112_19_gram70_run : box12112_19_gram69_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_19_gram70_run0 :=
  box12112_19_gram70_run0_eq

def box12112_19_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram70_run0 0 0 2 3 (77778195911086) false).map Grid.toRows)
def box12112_19_gram70_left : Option (Grid 12) := box12112_19_gram70_leftRows.map Grid.ofRows
theorem box12112_19_gram70_left_eq : splitChild? row12112Orientation.signs box12112_19_gram70_run0 0 0 2 3 (77778195911086) false = box12112_19_gram70_left := by decide +kernel

def box12112_19_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram70_run0 0 0 2 3 (77778195911086) true).map Grid.toRows)
def box12112_19_gram70_right : Option (Grid 12) := box12112_19_gram70_rightRows.map Grid.ofRows
theorem box12112_19_gram70_right_eq : splitChild? row12112Orientation.signs box12112_19_gram70_run0 0 0 2 3 (77778195911086) true = box12112_19_gram70_right := by decide +kernel

def box12112_19_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram70_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_19_gram71_run0 : Option (Grid 12) := box12112_19_gram71_run0Rows.map Grid.ofRows
theorem box12112_19_gram71_run0_eq : (box12112_19_gram70_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_19_gram71_run0 := by decide +kernel

theorem box12112_19_gram71_run : box12112_19_gram70_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_19_gram71_run0 :=
  box12112_19_gram71_run0_eq

def box12112_19_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram71_run0 0 0 3 6 (-30406880371882) false).map Grid.toRows)
def box12112_19_gram71_left : Option (Grid 12) := box12112_19_gram71_leftRows.map Grid.ofRows
theorem box12112_19_gram71_left_eq : splitChild? row12112Orientation.signs box12112_19_gram71_run0 0 0 3 6 (-30406880371882) false = box12112_19_gram71_left := by decide +kernel

def box12112_19_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram71_run0 0 0 3 6 (-30406880371882) true).map Grid.toRows)
def box12112_19_gram71_right : Option (Grid 12) := box12112_19_gram71_rightRows.map Grid.ofRows
theorem box12112_19_gram71_right_eq : splitChild? row12112Orientation.signs box12112_19_gram71_run0 0 0 3 6 (-30406880371882) true = box12112_19_gram71_right := by decide +kernel

theorem box12112_19_gram72_run : box12112_19_gram71_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram71_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram71_left

def box12112_19_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram71_left 0 0 2 8 (-161577011761073) false).map Grid.toRows)
def box12112_19_gram72_left : Option (Grid 12) := box12112_19_gram72_leftRows.map Grid.ofRows
theorem box12112_19_gram72_left_eq : splitChild? row12112Orientation.signs box12112_19_gram71_left 0 0 2 8 (-161577011761073) false = box12112_19_gram72_left := by decide +kernel

def box12112_19_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram71_left 0 0 2 8 (-161577011761073) true).map Grid.toRows)
def box12112_19_gram72_right : Option (Grid 12) := box12112_19_gram72_rightRows.map Grid.ofRows
theorem box12112_19_gram72_right_eq : splitChild? row12112Orientation.signs box12112_19_gram71_left 0 0 2 8 (-161577011761073) true = box12112_19_gram72_right := by decide +kernel

def box12112_19_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram71_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_19_gram155_run0 : Option (Grid 12) := box12112_19_gram155_run0Rows.map Grid.ofRows
theorem box12112_19_gram155_run0_eq : (box12112_19_gram71_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_19_gram155_run0 := by decide +kernel

theorem box12112_19_gram155_run : box12112_19_gram71_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_19_gram155_run0 :=
  box12112_19_gram155_run0_eq

def box12112_19_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_run0 0 0 2 8 (-161577011761073) false).map Grid.toRows)
def box12112_19_gram155_left : Option (Grid 12) := box12112_19_gram155_leftRows.map Grid.ofRows
theorem box12112_19_gram155_left_eq : splitChild? row12112Orientation.signs box12112_19_gram155_run0 0 0 2 8 (-161577011761073) false = box12112_19_gram155_left := by decide +kernel

def box12112_19_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_run0 0 0 2 8 (-161577011761073) true).map Grid.toRows)
def box12112_19_gram155_right : Option (Grid 12) := box12112_19_gram155_rightRows.map Grid.ofRows
theorem box12112_19_gram155_right_eq : splitChild? row12112Orientation.signs box12112_19_gram155_run0 0 0 2 8 (-161577011761073) true = box12112_19_gram155_right := by decide +kernel

theorem box12112_19_gram205_run : box12112_19_gram155_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram155_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram155_right

def box12112_19_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_right 0 0 2 3 (50819758165927) false).map Grid.toRows)
def box12112_19_gram205_left : Option (Grid 12) := box12112_19_gram205_leftRows.map Grid.ofRows
theorem box12112_19_gram205_left_eq : splitChild? row12112Orientation.signs box12112_19_gram155_right 0 0 2 3 (50819758165927) false = box12112_19_gram205_left := by decide +kernel

def box12112_19_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_right 0 0 2 3 (50819758165927) true).map Grid.toRows)
def box12112_19_gram205_right : Option (Grid 12) := box12112_19_gram205_rightRows.map Grid.ofRows
theorem box12112_19_gram205_right_eq : splitChild? row12112Orientation.signs box12112_19_gram155_right 0 0 2 3 (50819758165927) true = box12112_19_gram205_right := by decide +kernel

def box12112_19_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram205_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_19_gram206_run0 : Option (Grid 12) := box12112_19_gram206_run0Rows.map Grid.ofRows
theorem box12112_19_gram206_run0_eq : (box12112_19_gram205_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_19_gram206_run0 := by decide +kernel

theorem box12112_19_gram206_run : box12112_19_gram205_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_19_gram206_run0 :=
  box12112_19_gram206_run0_eq

def box12112_19_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram206_run0 0 0 3 6 (-6617968113910) false).map Grid.toRows)
def box12112_19_gram206_left : Option (Grid 12) := box12112_19_gram206_leftRows.map Grid.ofRows
theorem box12112_19_gram206_left_eq : splitChild? row12112Orientation.signs box12112_19_gram206_run0 0 0 3 6 (-6617968113910) false = box12112_19_gram206_left := by decide +kernel

def box12112_19_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram206_run0 0 0 3 6 (-6617968113910) true).map Grid.toRows)
def box12112_19_gram206_right : Option (Grid 12) := box12112_19_gram206_rightRows.map Grid.ofRows
theorem box12112_19_gram206_right_eq : splitChild? row12112Orientation.signs box12112_19_gram206_run0 0 0 3 6 (-6617968113910) true = box12112_19_gram206_right := by decide +kernel

theorem box12112_19_gram317_run : box12112_19_gram69_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram69_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram69_right

def box12112_19_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram69_right 0 0 2 3 (88332718039032) false).map Grid.toRows)
def box12112_19_gram317_left : Option (Grid 12) := box12112_19_gram317_leftRows.map Grid.ofRows
theorem box12112_19_gram317_left_eq : splitChild? row12112Orientation.signs box12112_19_gram69_right 0 0 2 3 (88332718039032) false = box12112_19_gram317_left := by decide +kernel

def box12112_19_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram69_right 0 0 2 3 (88332718039032) true).map Grid.toRows)
def box12112_19_gram317_right : Option (Grid 12) := box12112_19_gram317_rightRows.map Grid.ofRows
theorem box12112_19_gram317_right_eq : splitChild? row12112Orientation.signs box12112_19_gram69_right 0 0 2 3 (88332718039032) true = box12112_19_gram317_right := by decide +kernel

def box12112_19_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram317_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_19_gram318_run0 : Option (Grid 12) := box12112_19_gram318_run0Rows.map Grid.ofRows
theorem box12112_19_gram318_run0_eq : (box12112_19_gram317_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_19_gram318_run0 := by decide +kernel

theorem box12112_19_gram318_run : box12112_19_gram317_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_19_gram318_run0 :=
  box12112_19_gram318_run0_eq

def box12112_19_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram318_run0 0 0 3 6 (-30406880371882) false).map Grid.toRows)
def box12112_19_gram318_left : Option (Grid 12) := box12112_19_gram318_leftRows.map Grid.ofRows
theorem box12112_19_gram318_left_eq : splitChild? row12112Orientation.signs box12112_19_gram318_run0 0 0 3 6 (-30406880371882) false = box12112_19_gram318_left := by decide +kernel

def box12112_19_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram318_run0 0 0 3 6 (-30406880371882) true).map Grid.toRows)
def box12112_19_gram318_right : Option (Grid 12) := box12112_19_gram318_rightRows.map Grid.ofRows
theorem box12112_19_gram318_right_eq : splitChild? row12112Orientation.signs box12112_19_gram318_run0 0 0 3 6 (-30406880371882) true = box12112_19_gram318_right := by decide +kernel

def box12112_19_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram318_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_19_gram319_run0 : Option (Grid 12) := box12112_19_gram319_run0Rows.map Grid.ofRows
theorem box12112_19_gram319_run0_eq : (box12112_19_gram318_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_19_gram319_run0 := by decide +kernel

theorem box12112_19_gram319_run : box12112_19_gram318_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_19_gram319_run0 :=
  box12112_19_gram319_run0_eq

def box12112_19_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram319_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
def box12112_19_gram319_left : Option (Grid 12) := box12112_19_gram319_leftRows.map Grid.ofRows
theorem box12112_19_gram319_left_eq : splitChild? row12112Orientation.signs box12112_19_gram319_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram319_left := by decide +kernel

def box12112_19_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram319_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
def box12112_19_gram319_right : Option (Grid 12) := box12112_19_gram319_rightRows.map Grid.ofRows
theorem box12112_19_gram319_right_eq : splitChild? row12112Orientation.signs box12112_19_gram319_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram319_right := by decide +kernel

theorem box12112_19_gram320_run : box12112_19_gram319_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram319_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram319_left

def box12112_19_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram319_left 0 0 2 3 (56097019229900) false).map Grid.toRows)
def box12112_19_gram320_left : Option (Grid 12) := box12112_19_gram320_leftRows.map Grid.ofRows
theorem box12112_19_gram320_left_eq : splitChild? row12112Orientation.signs box12112_19_gram319_left 0 0 2 3 (56097019229900) false = box12112_19_gram320_left := by decide +kernel

def box12112_19_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram319_left 0 0 2 3 (56097019229900) true).map Grid.toRows)
def box12112_19_gram320_right : Option (Grid 12) := box12112_19_gram320_rightRows.map Grid.ofRows
theorem box12112_19_gram320_right_eq : splitChild? row12112Orientation.signs box12112_19_gram319_left 0 0 2 3 (56097019229900) true = box12112_19_gram320_right := by decide +kernel

def box12112_19_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram318_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_19_gram392_run0 : Option (Grid 12) := box12112_19_gram392_run0Rows.map Grid.ofRows
theorem box12112_19_gram392_run0_eq : (box12112_19_gram318_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_19_gram392_run0 := by decide +kernel

theorem box12112_19_gram392_run : box12112_19_gram318_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_19_gram392_run0 :=
  box12112_19_gram392_run0_eq

def box12112_19_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram392_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
def box12112_19_gram392_left : Option (Grid 12) := box12112_19_gram392_leftRows.map Grid.ofRows
theorem box12112_19_gram392_left_eq : splitChild? row12112Orientation.signs box12112_19_gram392_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram392_left := by decide +kernel

def box12112_19_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram392_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
def box12112_19_gram392_right : Option (Grid 12) := box12112_19_gram392_rightRows.map Grid.ofRows
theorem box12112_19_gram392_right_eq : splitChild? row12112Orientation.signs box12112_19_gram392_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram392_right := by decide +kernel

theorem box12112_19_gram393_run : box12112_19_gram392_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram392_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram392_left

def box12112_19_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram392_left 0 0 2 3 (56097019229900) false).map Grid.toRows)
def box12112_19_gram393_left : Option (Grid 12) := box12112_19_gram393_leftRows.map Grid.ofRows
theorem box12112_19_gram393_left_eq : splitChild? row12112Orientation.signs box12112_19_gram392_left 0 0 2 3 (56097019229900) false = box12112_19_gram393_left := by decide +kernel

def box12112_19_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram392_left 0 0 2 3 (56097019229900) true).map Grid.toRows)
def box12112_19_gram393_right : Option (Grid 12) := box12112_19_gram393_rightRows.map Grid.ofRows
theorem box12112_19_gram393_right_eq : splitChild? row12112Orientation.signs box12112_19_gram392_left 0 0 2 3 (56097019229900) true = box12112_19_gram393_right := by decide +kernel

def box12112_19_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram393_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_19_gram401_run0 : Option (Grid 12) := box12112_19_gram401_run0Rows.map Grid.ofRows
theorem box12112_19_gram401_run0_eq : (box12112_19_gram393_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_19_gram401_run0 := by decide +kernel

theorem box12112_19_gram401_run : box12112_19_gram393_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_19_gram401_run0 :=
  box12112_19_gram401_run0_eq

def box12112_19_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram401_run0 0 0 3 6 (-6617968113910) false).map Grid.toRows)
def box12112_19_gram401_left : Option (Grid 12) := box12112_19_gram401_leftRows.map Grid.ofRows
theorem box12112_19_gram401_left_eq : splitChild? row12112Orientation.signs box12112_19_gram401_run0 0 0 3 6 (-6617968113910) false = box12112_19_gram401_left := by decide +kernel

def box12112_19_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram401_run0 0 0 3 6 (-6617968113910) true).map Grid.toRows)
def box12112_19_gram401_right : Option (Grid 12) := box12112_19_gram401_rightRows.map Grid.ofRows
theorem box12112_19_gram401_right_eq : splitChild? row12112Orientation.signs box12112_19_gram401_run0 0 0 3 6 (-6617968113910) true = box12112_19_gram401_right := by decide +kernel

theorem box12112_19_gram506_run : box12112_19_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram0_right

def box12112_19_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_right 0 0 3 6 (112326593175952) false).map Grid.toRows)
def box12112_19_gram506_left : Option (Grid 12) := box12112_19_gram506_leftRows.map Grid.ofRows
theorem box12112_19_gram506_left_eq : splitChild? row12112Orientation.signs box12112_19_gram0_right 0 0 3 6 (112326593175952) false = box12112_19_gram506_left := by decide +kernel

def box12112_19_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram0_right 0 0 3 6 (112326593175952) true).map Grid.toRows)
def box12112_19_gram506_right : Option (Grid 12) := box12112_19_gram506_rightRows.map Grid.ofRows
theorem box12112_19_gram506_right_eq : splitChild? row12112Orientation.signs box12112_19_gram0_right 0 0 3 6 (112326593175952) true = box12112_19_gram506_right := by decide +kernel

def box12112_19_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram506_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_19_gram507_run0 : Option (Grid 12) := box12112_19_gram507_run0Rows.map Grid.ofRows
theorem box12112_19_gram507_run0_eq : (box12112_19_gram506_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_19_gram507_run0 := by decide +kernel

theorem box12112_19_gram507_run : box12112_19_gram506_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_19_gram507_run0 :=
  box12112_19_gram507_run0_eq

def box12112_19_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram507_run0 0 0 2 8 (-115671781314305) false).map Grid.toRows)
def box12112_19_gram507_left : Option (Grid 12) := box12112_19_gram507_leftRows.map Grid.ofRows
theorem box12112_19_gram507_left_eq : splitChild? row12112Orientation.signs box12112_19_gram507_run0 0 0 2 8 (-115671781314305) false = box12112_19_gram507_left := by decide +kernel

def box12112_19_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram507_run0 0 0 2 8 (-115671781314305) true).map Grid.toRows)
def box12112_19_gram507_right : Option (Grid 12) := box12112_19_gram507_rightRows.map Grid.ofRows
theorem box12112_19_gram507_right_eq : splitChild? row12112Orientation.signs box12112_19_gram507_run0 0 0 2 8 (-115671781314305) true = box12112_19_gram507_right := by decide +kernel

def box12112_19_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram507_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_19_gram508_run0 : Option (Grid 12) := box12112_19_gram508_run0Rows.map Grid.ofRows
theorem box12112_19_gram508_run0_eq : (box12112_19_gram507_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_19_gram508_run0 := by decide +kernel

theorem box12112_19_gram508_run : box12112_19_gram507_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_19_gram508_run0 :=
  box12112_19_gram508_run0_eq

def box12112_19_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram508_run0 0 0 2 3 (77778195911086) false).map Grid.toRows)
def box12112_19_gram508_left : Option (Grid 12) := box12112_19_gram508_leftRows.map Grid.ofRows
theorem box12112_19_gram508_left_eq : splitChild? row12112Orientation.signs box12112_19_gram508_run0 0 0 2 3 (77778195911086) false = box12112_19_gram508_left := by decide +kernel

def box12112_19_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram508_run0 0 0 2 3 (77778195911086) true).map Grid.toRows)
def box12112_19_gram508_right : Option (Grid 12) := box12112_19_gram508_rightRows.map Grid.ofRows
theorem box12112_19_gram508_right_eq : splitChild? row12112Orientation.signs box12112_19_gram508_run0 0 0 2 3 (77778195911086) true = box12112_19_gram508_right := by decide +kernel

theorem box12112_19_gram509_run : box12112_19_gram508_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram508_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram508_left

def box12112_19_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram508_left 0 0 3 6 (64748768660007) false).map Grid.toRows)
def box12112_19_gram509_left : Option (Grid 12) := box12112_19_gram509_leftRows.map Grid.ofRows
theorem box12112_19_gram509_left_eq : splitChild? row12112Orientation.signs box12112_19_gram508_left 0 0 3 6 (64748768660007) false = box12112_19_gram509_left := by decide +kernel

def box12112_19_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram508_left 0 0 3 6 (64748768660007) true).map Grid.toRows)
def box12112_19_gram509_right : Option (Grid 12) := box12112_19_gram509_rightRows.map Grid.ofRows
theorem box12112_19_gram509_right_eq : splitChild? row12112Orientation.signs box12112_19_gram508_left 0 0 3 6 (64748768660007) true = box12112_19_gram509_right := by decide +kernel

def box12112_19_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram509_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_19_gram510_run0 : Option (Grid 12) := box12112_19_gram510_run0Rows.map Grid.ofRows
theorem box12112_19_gram510_run0_eq : (box12112_19_gram509_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_19_gram510_run0 := by decide +kernel

theorem box12112_19_gram510_run : box12112_19_gram509_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_19_gram510_run0 :=
  box12112_19_gram510_run0_eq

def box12112_19_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_run0 0 0 2 8 (-161577011761073) false).map Grid.toRows)
def box12112_19_gram510_left : Option (Grid 12) := box12112_19_gram510_leftRows.map Grid.ofRows
theorem box12112_19_gram510_left_eq : splitChild? row12112Orientation.signs box12112_19_gram510_run0 0 0 2 8 (-161577011761073) false = box12112_19_gram510_left := by decide +kernel

def box12112_19_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_run0 0 0 2 8 (-161577011761073) true).map Grid.toRows)
def box12112_19_gram510_right : Option (Grid 12) := box12112_19_gram510_rightRows.map Grid.ofRows
theorem box12112_19_gram510_right_eq : splitChild? row12112Orientation.signs box12112_19_gram510_run0 0 0 2 8 (-161577011761073) true = box12112_19_gram510_right := by decide +kernel

theorem box12112_19_gram542_run : box12112_19_gram510_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram510_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram510_right

def box12112_19_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_right 0 0 2 3 (50819758165927) false).map Grid.toRows)
def box12112_19_gram542_left : Option (Grid 12) := box12112_19_gram542_leftRows.map Grid.ofRows
theorem box12112_19_gram542_left_eq : splitChild? row12112Orientation.signs box12112_19_gram510_right 0 0 2 3 (50819758165927) false = box12112_19_gram542_left := by decide +kernel

def box12112_19_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_right 0 0 2 3 (50819758165927) true).map Grid.toRows)
def box12112_19_gram542_right : Option (Grid 12) := box12112_19_gram542_rightRows.map Grid.ofRows
theorem box12112_19_gram542_right_eq : splitChild? row12112Orientation.signs box12112_19_gram510_right 0 0 2 3 (50819758165927) true = box12112_19_gram542_right := by decide +kernel

def box12112_19_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram542_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_19_gram543_run0 : Option (Grid 12) := box12112_19_gram543_run0Rows.map Grid.ofRows
theorem box12112_19_gram543_run0_eq : (box12112_19_gram542_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_19_gram543_run0 := by decide +kernel

theorem box12112_19_gram543_run : box12112_19_gram542_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_19_gram543_run0 :=
  box12112_19_gram543_run0_eq

def box12112_19_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram543_run0 0 0 3 6 (40959856402035) false).map Grid.toRows)
def box12112_19_gram543_left : Option (Grid 12) := box12112_19_gram543_leftRows.map Grid.ofRows
theorem box12112_19_gram543_left_eq : splitChild? row12112Orientation.signs box12112_19_gram543_run0 0 0 3 6 (40959856402035) false = box12112_19_gram543_left := by decide +kernel

def box12112_19_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram543_run0 0 0 3 6 (40959856402035) true).map Grid.toRows)
def box12112_19_gram543_right : Option (Grid 12) := box12112_19_gram543_rightRows.map Grid.ofRows
theorem box12112_19_gram543_right_eq : splitChild? row12112Orientation.signs box12112_19_gram543_run0 0 0 3 6 (40959856402035) true = box12112_19_gram543_right := by decide +kernel

def box12112_19_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram542_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_19_gram590_run0 : Option (Grid 12) := box12112_19_gram590_run0Rows.map Grid.ofRows
theorem box12112_19_gram590_run0_eq : (box12112_19_gram542_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_19_gram590_run0 := by decide +kernel

theorem box12112_19_gram590_run : box12112_19_gram542_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_19_gram590_run0 :=
  box12112_19_gram590_run0_eq

def box12112_19_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram590_run0 0 0 3 6 (40959856402035) false).map Grid.toRows)
def box12112_19_gram590_left : Option (Grid 12) := box12112_19_gram590_leftRows.map Grid.ofRows
theorem box12112_19_gram590_left_eq : splitChild? row12112Orientation.signs box12112_19_gram590_run0 0 0 3 6 (40959856402035) false = box12112_19_gram590_left := by decide +kernel

def box12112_19_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram590_run0 0 0 3 6 (40959856402035) true).map Grid.toRows)
def box12112_19_gram590_right : Option (Grid 12) := box12112_19_gram590_rightRows.map Grid.ofRows
theorem box12112_19_gram590_right_eq : splitChild? row12112Orientation.signs box12112_19_gram590_run0 0 0 3 6 (40959856402035) true = box12112_19_gram590_right := by decide +kernel

def box12112_19_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram509_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_19_gram641_run0 : Option (Grid 12) := box12112_19_gram641_run0Rows.map Grid.ofRows
theorem box12112_19_gram641_run0_eq : (box12112_19_gram509_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_19_gram641_run0 := by decide +kernel

theorem box12112_19_gram641_run : box12112_19_gram509_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_19_gram641_run0 :=
  box12112_19_gram641_run0_eq

def box12112_19_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram641_run0 0 0 2 8 (-161577011761073) false).map Grid.toRows)
def box12112_19_gram641_left : Option (Grid 12) := box12112_19_gram641_leftRows.map Grid.ofRows
theorem box12112_19_gram641_left_eq : splitChild? row12112Orientation.signs box12112_19_gram641_run0 0 0 2 8 (-161577011761073) false = box12112_19_gram641_left := by decide +kernel

def box12112_19_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram641_run0 0 0 2 8 (-161577011761073) true).map Grid.toRows)
def box12112_19_gram641_right : Option (Grid 12) := box12112_19_gram641_rightRows.map Grid.ofRows
theorem box12112_19_gram641_right_eq : splitChild? row12112Orientation.signs box12112_19_gram641_run0 0 0 2 8 (-161577011761073) true = box12112_19_gram641_right := by decide +kernel

def box12112_19_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram507_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_19_gram713_run0 : Option (Grid 12) := box12112_19_gram713_run0Rows.map Grid.ofRows
theorem box12112_19_gram713_run0_eq : (box12112_19_gram507_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_19_gram713_run0 := by decide +kernel

theorem box12112_19_gram713_run : box12112_19_gram507_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_19_gram713_run0 :=
  box12112_19_gram713_run0_eq

def box12112_19_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram713_run0 0 0 2 3 (88502029932276) false).map Grid.toRows)
def box12112_19_gram713_left : Option (Grid 12) := box12112_19_gram713_leftRows.map Grid.ofRows
theorem box12112_19_gram713_left_eq : splitChild? row12112Orientation.signs box12112_19_gram713_run0 0 0 2 3 (88502029932276) false = box12112_19_gram713_left := by decide +kernel

def box12112_19_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram713_run0 0 0 2 3 (88502029932276) true).map Grid.toRows)
def box12112_19_gram713_right : Option (Grid 12) := box12112_19_gram713_rightRows.map Grid.ofRows
theorem box12112_19_gram713_right_eq : splitChild? row12112Orientation.signs box12112_19_gram713_run0 0 0 2 3 (88502029932276) true = box12112_19_gram713_right := by decide +kernel

theorem box12112_19_gram714_run : box12112_19_gram713_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram713_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram713_left

def box12112_19_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram713_left 0 0 3 6 (64748768660007) false).map Grid.toRows)
def box12112_19_gram714_left : Option (Grid 12) := box12112_19_gram714_leftRows.map Grid.ofRows
theorem box12112_19_gram714_left_eq : splitChild? row12112Orientation.signs box12112_19_gram713_left 0 0 3 6 (64748768660007) false = box12112_19_gram714_left := by decide +kernel

def box12112_19_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram713_left 0 0 3 6 (64748768660007) true).map Grid.toRows)
def box12112_19_gram714_right : Option (Grid 12) := box12112_19_gram714_rightRows.map Grid.ofRows
theorem box12112_19_gram714_right_eq : splitChild? row12112Orientation.signs box12112_19_gram713_left 0 0 3 6 (64748768660007) true = box12112_19_gram714_right := by decide +kernel

theorem box12112_19_gram840_run : box12112_19_gram506_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram506_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram506_right

def box12112_19_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram506_right 0 0 2 8 (-115671781314305) false).map Grid.toRows)
def box12112_19_gram840_left : Option (Grid 12) := box12112_19_gram840_leftRows.map Grid.ofRows
theorem box12112_19_gram840_left_eq : splitChild? row12112Orientation.signs box12112_19_gram506_right 0 0 2 8 (-115671781314305) false = box12112_19_gram840_left := by decide +kernel

def box12112_19_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram506_right 0 0 2 8 (-115671781314305) true).map Grid.toRows)
def box12112_19_gram840_right : Option (Grid 12) := box12112_19_gram840_rightRows.map Grid.ofRows
theorem box12112_19_gram840_right_eq : splitChild? row12112Orientation.signs box12112_19_gram506_right 0 0 2 8 (-115671781314305) true = box12112_19_gram840_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
