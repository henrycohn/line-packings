module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (204342036998912, 204526754952379)))).map Grid.toRows)
def box30328_3_start : Option (Grid 12) := box30328_3_startRows.map Grid.ofRows
theorem box30328_3_start_eq : (some (angleStart row30328Pattern row30328Cuts (204342036998912, 204526754952379))) = box30328_3_start := by decide +kernel

def box30328_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_3_gram0_run0 : Option (Grid 12) := box30328_3_gram0_run0Rows.map Grid.ofRows
theorem box30328_3_gram0_run0_eq : (box30328_3_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_3_gram0_run0 := by decide +kernel

theorem box30328_3_gram0_run : box30328_3_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_3_gram0_run0 :=
  box30328_3_gram0_run0_eq

def box30328_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram0_run0 0 0 0 5 (109871822293413) false).map Grid.toRows)
def box30328_3_gram0_left : Option (Grid 12) := box30328_3_gram0_leftRows.map Grid.ofRows
theorem box30328_3_gram0_left_eq : splitChild? row30328Orientation.signs box30328_3_gram0_run0 0 0 0 5 (109871822293413) false = box30328_3_gram0_left := by decide +kernel

def box30328_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram0_run0 0 0 0 5 (109871822293413) true).map Grid.toRows)
def box30328_3_gram0_right : Option (Grid 12) := box30328_3_gram0_rightRows.map Grid.ofRows
theorem box30328_3_gram0_right_eq : splitChild? row30328Orientation.signs box30328_3_gram0_run0 0 0 0 5 (109871822293413) true = box30328_3_gram0_right := by decide +kernel

def box30328_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
def box30328_3_gram1_run0 : Option (Grid 12) := box30328_3_gram1_run0Rows.map Grid.ofRows
theorem box30328_3_gram1_run0_eq : (box30328_3_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_3_gram1_run0 := by decide +kernel

theorem box30328_3_gram1_run : box30328_3_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_3_gram1_run0 :=
  box30328_3_gram1_run0_eq

def box30328_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram1_run0 0 0 0 7 (109871822293413) false).map Grid.toRows)
def box30328_3_gram1_left : Option (Grid 12) := box30328_3_gram1_leftRows.map Grid.ofRows
theorem box30328_3_gram1_left_eq : splitChild? row30328Orientation.signs box30328_3_gram1_run0 0 0 0 7 (109871822293413) false = box30328_3_gram1_left := by decide +kernel

def box30328_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram1_run0 0 0 0 7 (109871822293413) true).map Grid.toRows)
def box30328_3_gram1_right : Option (Grid 12) := box30328_3_gram1_rightRows.map Grid.ofRows
theorem box30328_3_gram1_right_eq : splitChild? row30328Orientation.signs box30328_3_gram1_run0 0 0 0 7 (109871822293413) true = box30328_3_gram1_right := by decide +kernel

def box30328_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_3_gram68_run0 : Option (Grid 12) := box30328_3_gram68_run0Rows.map Grid.ofRows
theorem box30328_3_gram68_run0_eq : (box30328_3_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_3_gram68_run0 := by decide +kernel

theorem box30328_3_gram68_run : box30328_3_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_3_gram68_run0 :=
  box30328_3_gram68_run0_eq

def box30328_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram68_run0 0 0 0 7 (109871822293413) false).map Grid.toRows)
def box30328_3_gram68_left : Option (Grid 12) := box30328_3_gram68_leftRows.map Grid.ofRows
theorem box30328_3_gram68_left_eq : splitChild? row30328Orientation.signs box30328_3_gram68_run0 0 0 0 7 (109871822293413) false = box30328_3_gram68_left := by decide +kernel

def box30328_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram68_run0 0 0 0 7 (109871822293413) true).map Grid.toRows)
def box30328_3_gram68_right : Option (Grid 12) := box30328_3_gram68_rightRows.map Grid.ofRows
theorem box30328_3_gram68_right_eq : splitChild? row30328Orientation.signs box30328_3_gram68_run0 0 0 0 7 (109871822293413) true = box30328_3_gram68_right := by decide +kernel

theorem box30328_3_gram69_run : box30328_3_gram68_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram68_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram68_left

def box30328_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram68_left 0 0 5 7 (-112796479525265) false).map Grid.toRows)
def box30328_3_gram69_left : Option (Grid 12) := box30328_3_gram69_leftRows.map Grid.ofRows
theorem box30328_3_gram69_left_eq : splitChild? row30328Orientation.signs box30328_3_gram68_left 0 0 5 7 (-112796479525265) false = box30328_3_gram69_left := by decide +kernel

def box30328_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram68_left 0 0 5 7 (-112796479525265) true).map Grid.toRows)
def box30328_3_gram69_right : Option (Grid 12) := box30328_3_gram69_rightRows.map Grid.ofRows
theorem box30328_3_gram69_right_eq : splitChild? row30328Orientation.signs box30328_3_gram68_left 0 0 5 7 (-112796479525265) true = box30328_3_gram69_right := by decide +kernel

theorem box30328_3_gram70_run : box30328_3_gram69_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram69_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram69_left

def box30328_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram69_left 0 0 0 5 (157199288622896) false).map Grid.toRows)
def box30328_3_gram70_left : Option (Grid 12) := box30328_3_gram70_leftRows.map Grid.ofRows
theorem box30328_3_gram70_left_eq : splitChild? row30328Orientation.signs box30328_3_gram69_left 0 0 0 5 (157199288622896) false = box30328_3_gram70_left := by decide +kernel

def box30328_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram69_left 0 0 0 5 (157199288622896) true).map Grid.toRows)
def box30328_3_gram70_right : Option (Grid 12) := box30328_3_gram70_rightRows.map Grid.ofRows
theorem box30328_3_gram70_right_eq : splitChild? row30328Orientation.signs box30328_3_gram69_left 0 0 0 5 (157199288622896) true = box30328_3_gram70_right := by decide +kernel

def box30328_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram70_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_3_gram71_run0 : Option (Grid 12) := box30328_3_gram71_run0Rows.map Grid.ofRows
theorem box30328_3_gram71_run0_eq : (box30328_3_gram70_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_3_gram71_run0 := by decide +kernel

theorem box30328_3_gram71_run : box30328_3_gram70_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_3_gram71_run0 :=
  box30328_3_gram71_run0_eq

def box30328_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_run0 0 0 0 7 (62544355963930) false).map Grid.toRows)
def box30328_3_gram71_left : Option (Grid 12) := box30328_3_gram71_leftRows.map Grid.ofRows
theorem box30328_3_gram71_left_eq : splitChild? row30328Orientation.signs box30328_3_gram71_run0 0 0 0 7 (62544355963930) false = box30328_3_gram71_left := by decide +kernel

def box30328_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_run0 0 0 0 7 (62544355963930) true).map Grid.toRows)
def box30328_3_gram71_right : Option (Grid 12) := box30328_3_gram71_rightRows.map Grid.ofRows
theorem box30328_3_gram71_right_eq : splitChild? row30328Orientation.signs box30328_3_gram71_run0 0 0 0 7 (62544355963930) true = box30328_3_gram71_right := by decide +kernel

theorem box30328_3_gram77_run : box30328_3_gram71_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram71_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram71_right

def box30328_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_right 0 0 5 7 (-158661617238822) false).map Grid.toRows)
def box30328_3_gram77_left : Option (Grid 12) := box30328_3_gram77_leftRows.map Grid.ofRows
theorem box30328_3_gram77_left_eq : splitChild? row30328Orientation.signs box30328_3_gram71_right 0 0 5 7 (-158661617238822) false = box30328_3_gram77_left := by decide +kernel

def box30328_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram71_right 0 0 5 7 (-158661617238822) true).map Grid.toRows)
def box30328_3_gram77_right : Option (Grid 12) := box30328_3_gram77_rightRows.map Grid.ofRows
theorem box30328_3_gram77_right_eq : splitChild? row30328Orientation.signs box30328_3_gram71_right 0 0 5 7 (-158661617238822) true = box30328_3_gram77_right := by decide +kernel

def box30328_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram77_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_3_gram78_run0 : Option (Grid 12) := box30328_3_gram78_run0Rows.map Grid.ofRows
theorem box30328_3_gram78_run0_eq : (box30328_3_gram77_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_3_gram78_run0 := by decide +kernel

theorem box30328_3_gram78_run : box30328_3_gram77_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_3_gram78_run0 :=
  box30328_3_gram78_run0_eq

def box30328_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram78_run0 0 0 0 5 (133535555458154) false).map Grid.toRows)
def box30328_3_gram78_left : Option (Grid 12) := box30328_3_gram78_leftRows.map Grid.ofRows
theorem box30328_3_gram78_left_eq : splitChild? row30328Orientation.signs box30328_3_gram78_run0 0 0 0 5 (133535555458154) false = box30328_3_gram78_left := by decide +kernel

def box30328_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram78_run0 0 0 0 5 (133535555458154) true).map Grid.toRows)
def box30328_3_gram78_right : Option (Grid 12) := box30328_3_gram78_rightRows.map Grid.ofRows
theorem box30328_3_gram78_right_eq : splitChild? row30328Orientation.signs box30328_3_gram78_run0 0 0 0 5 (133535555458154) true = box30328_3_gram78_right := by decide +kernel

def box30328_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram70_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_3_gram112_run0 : Option (Grid 12) := box30328_3_gram112_run0Rows.map Grid.ofRows
theorem box30328_3_gram112_run0_eq : (box30328_3_gram70_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_3_gram112_run0 := by decide +kernel

theorem box30328_3_gram112_run : box30328_3_gram70_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_3_gram112_run0 :=
  box30328_3_gram112_run0_eq

def box30328_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram112_run0 0 0 0 7 (62544355963930) false).map Grid.toRows)
def box30328_3_gram112_left : Option (Grid 12) := box30328_3_gram112_leftRows.map Grid.ofRows
theorem box30328_3_gram112_left_eq : splitChild? row30328Orientation.signs box30328_3_gram112_run0 0 0 0 7 (62544355963930) false = box30328_3_gram112_left := by decide +kernel

def box30328_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram112_run0 0 0 0 7 (62544355963930) true).map Grid.toRows)
def box30328_3_gram112_right : Option (Grid 12) := box30328_3_gram112_rightRows.map Grid.ofRows
theorem box30328_3_gram112_right_eq : splitChild? row30328Orientation.signs box30328_3_gram112_run0 0 0 0 7 (62544355963930) true = box30328_3_gram112_right := by decide +kernel

def box30328_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram112_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_3_gram132_run0 : Option (Grid 12) := box30328_3_gram132_run0Rows.map Grid.ofRows
theorem box30328_3_gram132_run0_eq : (box30328_3_gram112_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_3_gram132_run0 := by decide +kernel

theorem box30328_3_gram132_run : box30328_3_gram112_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_3_gram132_run0 :=
  box30328_3_gram132_run0_eq

def box30328_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram132_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
def box30328_3_gram132_left : Option (Grid 12) := box30328_3_gram132_leftRows.map Grid.ofRows
theorem box30328_3_gram132_left_eq : splitChild? row30328Orientation.signs box30328_3_gram132_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram132_left := by decide +kernel

def box30328_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram132_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
def box30328_3_gram132_right : Option (Grid 12) := box30328_3_gram132_rightRows.map Grid.ofRows
theorem box30328_3_gram132_right_eq : splitChild? row30328Orientation.signs box30328_3_gram132_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram132_right := by decide +kernel

theorem box30328_3_gram150_run : box30328_3_gram132_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram132_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram132_right

def box30328_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram132_right 0 0 0 5 (180863021787637) false).map Grid.toRows)
def box30328_3_gram150_left : Option (Grid 12) := box30328_3_gram150_leftRows.map Grid.ofRows
theorem box30328_3_gram150_left_eq : splitChild? row30328Orientation.signs box30328_3_gram132_right 0 0 0 5 (180863021787637) false = box30328_3_gram150_left := by decide +kernel

def box30328_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram132_right 0 0 0 5 (180863021787637) true).map Grid.toRows)
def box30328_3_gram150_right : Option (Grid 12) := box30328_3_gram150_rightRows.map Grid.ofRows
theorem box30328_3_gram150_right_eq : splitChild? row30328Orientation.signs box30328_3_gram132_right 0 0 0 5 (180863021787637) true = box30328_3_gram150_right := by decide +kernel

def box30328_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram68_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_3_gram190_run0 : Option (Grid 12) := box30328_3_gram190_run0Rows.map Grid.ofRows
theorem box30328_3_gram190_run0_eq : (box30328_3_gram68_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_3_gram190_run0 := by decide +kernel

theorem box30328_3_gram190_run : box30328_3_gram68_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_3_gram190_run0 :=
  box30328_3_gram190_run0_eq

def box30328_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram190_run0 0 0 5 7 (-112796479525265) false).map Grid.toRows)
def box30328_3_gram190_left : Option (Grid 12) := box30328_3_gram190_leftRows.map Grid.ofRows
theorem box30328_3_gram190_left_eq : splitChild? row30328Orientation.signs box30328_3_gram190_run0 0 0 5 7 (-112796479525265) false = box30328_3_gram190_left := by decide +kernel

def box30328_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram190_run0 0 0 5 7 (-112796479525265) true).map Grid.toRows)
def box30328_3_gram190_right : Option (Grid 12) := box30328_3_gram190_rightRows.map Grid.ofRows
theorem box30328_3_gram190_right_eq : splitChild? row30328Orientation.signs box30328_3_gram190_run0 0 0 5 7 (-112796479525265) true = box30328_3_gram190_right := by decide +kernel

def box30328_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram190_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_3_gram191_run0 : Option (Grid 12) := box30328_3_gram191_run0Rows.map Grid.ofRows
theorem box30328_3_gram191_run0_eq : (box30328_3_gram190_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_3_gram191_run0 := by decide +kernel

theorem box30328_3_gram191_run : box30328_3_gram190_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_3_gram191_run0 :=
  box30328_3_gram191_run0_eq

def box30328_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram191_run0 0 0 0 5 (157199288622896) false).map Grid.toRows)
def box30328_3_gram191_left : Option (Grid 12) := box30328_3_gram191_leftRows.map Grid.ofRows
theorem box30328_3_gram191_left_eq : splitChild? row30328Orientation.signs box30328_3_gram191_run0 0 0 0 5 (157199288622896) false = box30328_3_gram191_left := by decide +kernel

def box30328_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram191_run0 0 0 0 5 (157199288622896) true).map Grid.toRows)
def box30328_3_gram191_right : Option (Grid 12) := box30328_3_gram191_rightRows.map Grid.ofRows
theorem box30328_3_gram191_right_eq : splitChild? row30328Orientation.signs box30328_3_gram191_run0 0 0 0 5 (157199288622896) true = box30328_3_gram191_right := by decide +kernel

theorem box30328_3_gram192_run : box30328_3_gram191_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram191_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram191_left

def box30328_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram191_left 0 0 0 7 (157199288622896) false).map Grid.toRows)
def box30328_3_gram192_left : Option (Grid 12) := box30328_3_gram192_leftRows.map Grid.ofRows
theorem box30328_3_gram192_left_eq : splitChild? row30328Orientation.signs box30328_3_gram191_left 0 0 0 7 (157199288622896) false = box30328_3_gram192_left := by decide +kernel

def box30328_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram191_left 0 0 0 7 (157199288622896) true).map Grid.toRows)
def box30328_3_gram192_right : Option (Grid 12) := box30328_3_gram192_rightRows.map Grid.ofRows
theorem box30328_3_gram192_right_eq : splitChild? row30328Orientation.signs box30328_3_gram191_left 0 0 0 7 (157199288622896) true = box30328_3_gram192_right := by decide +kernel

def box30328_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram192_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_3_gram193_run0 : Option (Grid 12) := box30328_3_gram193_run0Rows.map Grid.ofRows
theorem box30328_3_gram193_run0_eq : (box30328_3_gram192_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_3_gram193_run0 := by decide +kernel

theorem box30328_3_gram193_run : box30328_3_gram192_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_3_gram193_run0 :=
  box30328_3_gram193_run0_eq

def box30328_3_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram193_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
def box30328_3_gram193_left : Option (Grid 12) := box30328_3_gram193_leftRows.map Grid.ofRows
theorem box30328_3_gram193_left_eq : splitChild? row30328Orientation.signs box30328_3_gram193_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram193_left := by decide +kernel

def box30328_3_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram193_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
def box30328_3_gram193_right : Option (Grid 12) := box30328_3_gram193_rightRows.map Grid.ofRows
theorem box30328_3_gram193_right_eq : splitChild? row30328Orientation.signs box30328_3_gram193_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram193_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
