module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27031_4_start : Option (Grid 12) := box27031_4_startRows.map Grid.ofRows
theorem box27031_4_start_eq : (some (angleStart row27031Pattern row27031Cuts (205265626766245, 205635062673177))) = box27031_4_start := by decide +kernel

def box27031_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_start.bind (run row27031Orientation.signs 7 0x2130421032102130321021303210))).map Grid.toRows)
def box27031_4_gram0_run0 : Option (Grid 12) := box27031_4_gram0_run0Rows.map Grid.ofRows
theorem box27031_4_gram0_run0_eq : (box27031_4_start.bind (run row27031Orientation.signs 7 0x2130421032102130321021303210)) = box27031_4_gram0_run0 := by decide +kernel

theorem box27031_4_gram0_run : box27031_4_start.bind (run row27031Orientation.signs 7 0x2130421032102130321021303210) = box27031_4_gram0_run0 :=
  box27031_4_gram0_run0_eq

def box27031_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_run0 0 0 0 10 (-15635546878045) false).map Grid.toRows)
def box27031_4_gram0_left : Option (Grid 12) := box27031_4_gram0_leftRows.map Grid.ofRows
theorem box27031_4_gram0_left_eq : splitChild? row27031Orientation.signs box27031_4_gram0_run0 0 0 0 10 (-15635546878045) false = box27031_4_gram0_left := by decide +kernel

def box27031_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_run0 0 0 0 10 (-15635546878045) true).map Grid.toRows)
def box27031_4_gram0_right : Option (Grid 12) := box27031_4_gram0_rightRows.map Grid.ofRows
theorem box27031_4_gram0_right_eq : splitChild? row27031Orientation.signs box27031_4_gram0_run0 0 0 0 10 (-15635546878045) true = box27031_4_gram0_right := by decide +kernel

theorem box27031_4_gram1_run : box27031_4_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram0_left

def box27031_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_left 0 0 0 10 (-110635304775611) false).map Grid.toRows)
def box27031_4_gram1_left : Option (Grid 12) := box27031_4_gram1_leftRows.map Grid.ofRows
theorem box27031_4_gram1_left_eq : splitChild? row27031Orientation.signs box27031_4_gram0_left 0 0 0 10 (-110635304775611) false = box27031_4_gram1_left := by decide +kernel

def box27031_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_left 0 0 0 10 (-110635304775611) true).map Grid.toRows)
def box27031_4_gram1_right : Option (Grid 12) := box27031_4_gram1_rightRows.map Grid.ofRows
theorem box27031_4_gram1_right_eq : splitChild? row27031Orientation.signs box27031_4_gram0_left 0 0 0 10 (-110635304775611) true = box27031_4_gram1_right := by decide +kernel

theorem box27031_4_gram2_run : box27031_4_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram1_left

def box27031_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram1_left 0 0 0 7 (111770001300543) false).map Grid.toRows)
def box27031_4_gram2_left : Option (Grid 12) := box27031_4_gram2_leftRows.map Grid.ofRows
theorem box27031_4_gram2_left_eq : splitChild? row27031Orientation.signs box27031_4_gram1_left 0 0 0 7 (111770001300543) false = box27031_4_gram2_left := by decide +kernel

def box27031_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram1_left 0 0 0 7 (111770001300543) true).map Grid.toRows)
def box27031_4_gram2_right : Option (Grid 12) := box27031_4_gram2_rightRows.map Grid.ofRows
theorem box27031_4_gram2_right_eq : splitChild? row27031Orientation.signs box27031_4_gram1_left 0 0 0 7 (111770001300543) true = box27031_4_gram2_right := by decide +kernel

theorem box27031_4_gram131_run : box27031_4_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram1_right

def box27031_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram1_right 0 0 0 7 (111770001300543) false).map Grid.toRows)
def box27031_4_gram131_left : Option (Grid 12) := box27031_4_gram131_leftRows.map Grid.ofRows
theorem box27031_4_gram131_left_eq : splitChild? row27031Orientation.signs box27031_4_gram1_right 0 0 0 7 (111770001300543) false = box27031_4_gram131_left := by decide +kernel

def box27031_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram1_right 0 0 0 7 (111770001300543) true).map Grid.toRows)
def box27031_4_gram131_right : Option (Grid 12) := box27031_4_gram131_rightRows.map Grid.ofRows
theorem box27031_4_gram131_right_eq : splitChild? row27031Orientation.signs box27031_4_gram1_right 0 0 0 7 (111770001300543) true = box27031_4_gram131_right := by decide +kernel

def box27031_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram131_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_4_gram221_run0 : Option (Grid 12) := box27031_4_gram221_run0Rows.map Grid.ofRows
theorem box27031_4_gram221_run0_eq : (box27031_4_gram131_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram221_run0 := by decide +kernel

theorem box27031_4_gram221_run : box27031_4_gram131_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram221_run0 :=
  box27031_4_gram221_run0_eq

def box27031_4_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram221_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
def box27031_4_gram221_left : Option (Grid 12) := box27031_4_gram221_leftRows.map Grid.ofRows
theorem box27031_4_gram221_left_eq : splitChild? row27031Orientation.signs box27031_4_gram221_run0 0 0 4 7 (-111770001300544) false = box27031_4_gram221_left := by decide +kernel

def box27031_4_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram221_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
def box27031_4_gram221_right : Option (Grid 12) := box27031_4_gram221_rightRows.map Grid.ofRows
theorem box27031_4_gram221_right_eq : splitChild? row27031Orientation.signs box27031_4_gram221_run0 0 0 4 7 (-111770001300544) true = box27031_4_gram221_right := by decide +kernel

theorem box27031_4_gram348_run : box27031_4_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram0_right

def box27031_4_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_right 0 0 0 10 (79364211019521) false).map Grid.toRows)
def box27031_4_gram348_left : Option (Grid 12) := box27031_4_gram348_leftRows.map Grid.ofRows
theorem box27031_4_gram348_left_eq : splitChild? row27031Orientation.signs box27031_4_gram0_right 0 0 0 10 (79364211019521) false = box27031_4_gram348_left := by decide +kernel

def box27031_4_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram0_right 0 0 0 10 (79364211019521) true).map Grid.toRows)
def box27031_4_gram348_right : Option (Grid 12) := box27031_4_gram348_rightRows.map Grid.ofRows
theorem box27031_4_gram348_right_eq : splitChild? row27031Orientation.signs box27031_4_gram0_right 0 0 0 10 (79364211019521) true = box27031_4_gram348_right := by decide +kernel

theorem box27031_4_gram349_run : box27031_4_gram348_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram348_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram348_left

def box27031_4_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram348_left 0 0 4 7 (-111770001300544) false).map Grid.toRows)
def box27031_4_gram349_left : Option (Grid 12) := box27031_4_gram349_leftRows.map Grid.ofRows
theorem box27031_4_gram349_left_eq : splitChild? row27031Orientation.signs box27031_4_gram348_left 0 0 4 7 (-111770001300544) false = box27031_4_gram349_left := by decide +kernel

def box27031_4_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram348_left 0 0 4 7 (-111770001300544) true).map Grid.toRows)
def box27031_4_gram349_right : Option (Grid 12) := box27031_4_gram349_rightRows.map Grid.ofRows
theorem box27031_4_gram349_right_eq : splitChild? row27031Orientation.signs box27031_4_gram348_left 0 0 4 7 (-111770001300544) true = box27031_4_gram349_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
