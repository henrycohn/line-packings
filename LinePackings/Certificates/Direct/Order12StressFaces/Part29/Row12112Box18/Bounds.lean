module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_18_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (207112806300908, 207297524254374)))).map Grid.toRows)
def box12112_18_start : Option (Grid 12) := box12112_18_startRows.map Grid.ofRows
theorem box12112_18_start_eq : (some (angleStart row12112Pattern row12112Cuts (207112806300908, 207297524254374))) = box12112_18_start := by decide +kernel

def box12112_18_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_start.bind (run row12112Orientation.signs 4 0x3210b38740316320))).map Grid.toRows)
def box12112_18_gram0_run0 : Option (Grid 12) := box12112_18_gram0_run0Rows.map Grid.ofRows
theorem box12112_18_gram0_run0_eq : (box12112_18_start.bind (run row12112Orientation.signs 4 0x3210b38740316320)) = box12112_18_gram0_run0 := by decide +kernel

theorem box12112_18_gram0_run : box12112_18_start.bind (run row12112Orientation.signs 4 0x3210b38740316320) = box12112_18_gram0_run0 :=
  box12112_18_gram0_run0_eq

def box12112_18_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_run0 0 0 3 6 (16755786033501) false).map Grid.toRows)
def box12112_18_gram0_left : Option (Grid 12) := box12112_18_gram0_leftRows.map Grid.ofRows
theorem box12112_18_gram0_left_eq : splitChild? row12112Orientation.signs box12112_18_gram0_run0 0 0 3 6 (16755786033501) false = box12112_18_gram0_left := by decide +kernel

def box12112_18_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_run0 0 0 3 6 (16755786033501) true).map Grid.toRows)
def box12112_18_gram0_right : Option (Grid 12) := box12112_18_gram0_rightRows.map Grid.ofRows
theorem box12112_18_gram0_right_eq : splitChild? row12112Orientation.signs box12112_18_gram0_run0 0 0 3 6 (16755786033501) true = box12112_18_gram0_right := by decide +kernel

theorem box12112_18_gram1_run : box12112_18_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram0_left

def box12112_18_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_left 0 0 3 6 (-78515083076935) false).map Grid.toRows)
def box12112_18_gram1_left : Option (Grid 12) := box12112_18_gram1_leftRows.map Grid.ofRows
theorem box12112_18_gram1_left_eq : splitChild? row12112Orientation.signs box12112_18_gram0_left 0 0 3 6 (-78515083076935) false = box12112_18_gram1_left := by decide +kernel

def box12112_18_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_left 0 0 3 6 (-78515083076935) true).map Grid.toRows)
def box12112_18_gram1_right : Option (Grid 12) := box12112_18_gram1_rightRows.map Grid.ofRows
theorem box12112_18_gram1_right_eq : splitChild? row12112Orientation.signs box12112_18_gram0_left 0 0 3 6 (-78515083076935) true = box12112_18_gram1_right := by decide +kernel

theorem box12112_18_gram67_run : box12112_18_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram1_right

def box12112_18_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram1_right 0 0 2 8 (-115307465558144) false).map Grid.toRows)
def box12112_18_gram67_left : Option (Grid 12) := box12112_18_gram67_leftRows.map Grid.ofRows
theorem box12112_18_gram67_left_eq : splitChild? row12112Orientation.signs box12112_18_gram1_right 0 0 2 8 (-115307465558144) false = box12112_18_gram67_left := by decide +kernel

def box12112_18_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram1_right 0 0 2 8 (-115307465558144) true).map Grid.toRows)
def box12112_18_gram67_right : Option (Grid 12) := box12112_18_gram67_rightRows.map Grid.ofRows
theorem box12112_18_gram67_right_eq : splitChild? row12112Orientation.signs box12112_18_gram1_right 0 0 2 8 (-115307465558144) true = box12112_18_gram67_right := by decide +kernel

def box12112_18_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram67_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_18_gram68_run0 : Option (Grid 12) := box12112_18_gram68_run0Rows.map Grid.ofRows
theorem box12112_18_gram68_run0_eq : (box12112_18_gram67_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_18_gram68_run0 := by decide +kernel

theorem box12112_18_gram68_run : box12112_18_gram67_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_18_gram68_run0 :=
  box12112_18_gram68_run0_eq

def box12112_18_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram68_run0 0 0 2 3 (77768936429021) false).map Grid.toRows)
def box12112_18_gram68_left : Option (Grid 12) := box12112_18_gram68_leftRows.map Grid.ofRows
theorem box12112_18_gram68_left_eq : splitChild? row12112Orientation.signs box12112_18_gram68_run0 0 0 2 3 (77768936429021) false = box12112_18_gram68_left := by decide +kernel

def box12112_18_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram68_run0 0 0 2 3 (77768936429021) true).map Grid.toRows)
def box12112_18_gram68_right : Option (Grid 12) := box12112_18_gram68_rightRows.map Grid.ofRows
theorem box12112_18_gram68_right_eq : splitChild? row12112Orientation.signs box12112_18_gram68_run0 0 0 2 3 (77768936429021) true = box12112_18_gram68_right := by decide +kernel

def box12112_18_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram68_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_18_gram69_run0 : Option (Grid 12) := box12112_18_gram69_run0Rows.map Grid.ofRows
theorem box12112_18_gram69_run0_eq : (box12112_18_gram68_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_18_gram69_run0 := by decide +kernel

theorem box12112_18_gram69_run : box12112_18_gram68_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_18_gram69_run0 :=
  box12112_18_gram69_run0_eq

def box12112_18_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram69_run0 0 0 3 6 (-30879648521717) false).map Grid.toRows)
def box12112_18_gram69_left : Option (Grid 12) := box12112_18_gram69_leftRows.map Grid.ofRows
theorem box12112_18_gram69_left_eq : splitChild? row12112Orientation.signs box12112_18_gram69_run0 0 0 3 6 (-30879648521717) false = box12112_18_gram69_left := by decide +kernel

def box12112_18_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram69_run0 0 0 3 6 (-30879648521717) true).map Grid.toRows)
def box12112_18_gram69_right : Option (Grid 12) := box12112_18_gram69_rightRows.map Grid.ofRows
theorem box12112_18_gram69_right_eq : splitChild? row12112Orientation.signs box12112_18_gram69_run0 0 0 3 6 (-30879648521717) true = box12112_18_gram69_right := by decide +kernel

theorem box12112_18_gram70_run : box12112_18_gram69_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram69_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram69_left

def box12112_18_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram69_left 0 0 2 8 (-161302494906259) false).map Grid.toRows)
def box12112_18_gram70_left : Option (Grid 12) := box12112_18_gram70_leftRows.map Grid.ofRows
theorem box12112_18_gram70_left_eq : splitChild? row12112Orientation.signs box12112_18_gram69_left 0 0 2 8 (-161302494906259) false = box12112_18_gram70_left := by decide +kernel

def box12112_18_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram69_left 0 0 2 8 (-161302494906259) true).map Grid.toRows)
def box12112_18_gram70_right : Option (Grid 12) := box12112_18_gram70_rightRows.map Grid.ofRows
theorem box12112_18_gram70_right_eq : splitChild? row12112Orientation.signs box12112_18_gram69_left 0 0 2 8 (-161302494906259) true = box12112_18_gram70_right := by decide +kernel

def box12112_18_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram69_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_18_gram149_run0 : Option (Grid 12) := box12112_18_gram149_run0Rows.map Grid.ofRows
theorem box12112_18_gram149_run0_eq : (box12112_18_gram69_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_18_gram149_run0 := by decide +kernel

theorem box12112_18_gram149_run : box12112_18_gram69_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_18_gram149_run0 :=
  box12112_18_gram149_run0_eq

def box12112_18_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_run0 0 0 2 8 (-161302494906259) false).map Grid.toRows)
def box12112_18_gram149_left : Option (Grid 12) := box12112_18_gram149_leftRows.map Grid.ofRows
theorem box12112_18_gram149_left_eq : splitChild? row12112Orientation.signs box12112_18_gram149_run0 0 0 2 8 (-161302494906259) false = box12112_18_gram149_left := by decide +kernel

def box12112_18_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_run0 0 0 2 8 (-161302494906259) true).map Grid.toRows)
def box12112_18_gram149_right : Option (Grid 12) := box12112_18_gram149_rightRows.map Grid.ofRows
theorem box12112_18_gram149_right_eq : splitChild? row12112Orientation.signs box12112_18_gram149_run0 0 0 2 8 (-161302494906259) true = box12112_18_gram149_right := by decide +kernel

theorem box12112_18_gram183_run : box12112_18_gram149_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram149_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram149_right

def box12112_18_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_right 0 0 2 3 (50543171645467) false).map Grid.toRows)
def box12112_18_gram183_left : Option (Grid 12) := box12112_18_gram183_leftRows.map Grid.ofRows
theorem box12112_18_gram183_left_eq : splitChild? row12112Orientation.signs box12112_18_gram149_right 0 0 2 3 (50543171645467) false = box12112_18_gram183_left := by decide +kernel

def box12112_18_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram149_right 0 0 2 3 (50543171645467) true).map Grid.toRows)
def box12112_18_gram183_right : Option (Grid 12) := box12112_18_gram183_rightRows.map Grid.ofRows
theorem box12112_18_gram183_right_eq : splitChild? row12112Orientation.signs box12112_18_gram149_right 0 0 2 3 (50543171645467) true = box12112_18_gram183_right := by decide +kernel

def box12112_18_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram183_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_18_gram184_run0 : Option (Grid 12) := box12112_18_gram184_run0Rows.map Grid.ofRows
theorem box12112_18_gram184_run0_eq : (box12112_18_gram183_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_18_gram184_run0 := by decide +kernel

theorem box12112_18_gram184_run : box12112_18_gram183_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_18_gram184_run0 :=
  box12112_18_gram184_run0_eq

def box12112_18_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram184_run0 0 0 3 6 (-7061931244108) false).map Grid.toRows)
def box12112_18_gram184_left : Option (Grid 12) := box12112_18_gram184_leftRows.map Grid.ofRows
theorem box12112_18_gram184_left_eq : splitChild? row12112Orientation.signs box12112_18_gram184_run0 0 0 3 6 (-7061931244108) false = box12112_18_gram184_left := by decide +kernel

def box12112_18_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram184_run0 0 0 3 6 (-7061931244108) true).map Grid.toRows)
def box12112_18_gram184_right : Option (Grid 12) := box12112_18_gram184_rightRows.map Grid.ofRows
theorem box12112_18_gram184_right_eq : splitChild? row12112Orientation.signs box12112_18_gram184_run0 0 0 3 6 (-7061931244108) true = box12112_18_gram184_right := by decide +kernel

theorem box12112_18_gram291_run : box12112_18_gram67_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram67_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram67_right

def box12112_18_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram67_right 0 0 2 3 (87924722398899) false).map Grid.toRows)
def box12112_18_gram291_left : Option (Grid 12) := box12112_18_gram291_leftRows.map Grid.ofRows
theorem box12112_18_gram291_left_eq : splitChild? row12112Orientation.signs box12112_18_gram67_right 0 0 2 3 (87924722398899) false = box12112_18_gram291_left := by decide +kernel

def box12112_18_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram67_right 0 0 2 3 (87924722398899) true).map Grid.toRows)
def box12112_18_gram291_right : Option (Grid 12) := box12112_18_gram291_rightRows.map Grid.ofRows
theorem box12112_18_gram291_right_eq : splitChild? row12112Orientation.signs box12112_18_gram67_right 0 0 2 3 (87924722398899) true = box12112_18_gram291_right := by decide +kernel

def box12112_18_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram291_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_18_gram292_run0 : Option (Grid 12) := box12112_18_gram292_run0Rows.map Grid.ofRows
theorem box12112_18_gram292_run0_eq : (box12112_18_gram291_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_18_gram292_run0 := by decide +kernel

theorem box12112_18_gram292_run : box12112_18_gram291_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_18_gram292_run0 :=
  box12112_18_gram292_run0_eq

def box12112_18_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram292_run0 0 0 3 6 (-30879648521717) false).map Grid.toRows)
def box12112_18_gram292_left : Option (Grid 12) := box12112_18_gram292_leftRows.map Grid.ofRows
theorem box12112_18_gram292_left_eq : splitChild? row12112Orientation.signs box12112_18_gram292_run0 0 0 3 6 (-30879648521717) false = box12112_18_gram292_left := by decide +kernel

def box12112_18_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram292_run0 0 0 3 6 (-30879648521717) true).map Grid.toRows)
def box12112_18_gram292_right : Option (Grid 12) := box12112_18_gram292_rightRows.map Grid.ofRows
theorem box12112_18_gram292_right_eq : splitChild? row12112Orientation.signs box12112_18_gram292_run0 0 0 3 6 (-30879648521717) true = box12112_18_gram292_right := by decide +kernel

def box12112_18_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram292_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
def box12112_18_gram293_run0 : Option (Grid 12) := box12112_18_gram293_run0Rows.map Grid.ofRows
theorem box12112_18_gram293_run0_eq : (box12112_18_gram292_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_18_gram293_run0 := by decide +kernel

theorem box12112_18_gram293_run : box12112_18_gram292_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_18_gram293_run0 :=
  box12112_18_gram293_run0_eq

def box12112_18_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram293_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
def box12112_18_gram293_left : Option (Grid 12) := box12112_18_gram293_leftRows.map Grid.ofRows
theorem box12112_18_gram293_left_eq : splitChild? row12112Orientation.signs box12112_18_gram293_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram293_left := by decide +kernel

def box12112_18_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram293_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
def box12112_18_gram293_right : Option (Grid 12) := box12112_18_gram293_rightRows.map Grid.ofRows
theorem box12112_18_gram293_right_eq : splitChild? row12112Orientation.signs box12112_18_gram293_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram293_right := by decide +kernel

theorem box12112_18_gram294_run : box12112_18_gram293_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram293_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram293_left

def box12112_18_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram293_left 0 0 2 3 (55621064630406) false).map Grid.toRows)
def box12112_18_gram294_left : Option (Grid 12) := box12112_18_gram294_leftRows.map Grid.ofRows
theorem box12112_18_gram294_left_eq : splitChild? row12112Orientation.signs box12112_18_gram293_left 0 0 2 3 (55621064630406) false = box12112_18_gram294_left := by decide +kernel

def box12112_18_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram293_left 0 0 2 3 (55621064630406) true).map Grid.toRows)
def box12112_18_gram294_right : Option (Grid 12) := box12112_18_gram294_rightRows.map Grid.ofRows
theorem box12112_18_gram294_right_eq : splitChild? row12112Orientation.signs box12112_18_gram293_left 0 0 2 3 (55621064630406) true = box12112_18_gram294_right := by decide +kernel

def box12112_18_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram292_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_18_gram366_run0 : Option (Grid 12) := box12112_18_gram366_run0Rows.map Grid.ofRows
theorem box12112_18_gram366_run0_eq : (box12112_18_gram292_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_18_gram366_run0 := by decide +kernel

theorem box12112_18_gram366_run : box12112_18_gram292_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_18_gram366_run0 :=
  box12112_18_gram366_run0_eq

def box12112_18_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram366_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
def box12112_18_gram366_left : Option (Grid 12) := box12112_18_gram366_leftRows.map Grid.ofRows
theorem box12112_18_gram366_left_eq : splitChild? row12112Orientation.signs box12112_18_gram366_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram366_left := by decide +kernel

def box12112_18_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram366_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
def box12112_18_gram366_right : Option (Grid 12) := box12112_18_gram366_rightRows.map Grid.ofRows
theorem box12112_18_gram366_right_eq : splitChild? row12112Orientation.signs box12112_18_gram366_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram366_right := by decide +kernel

theorem box12112_18_gram367_run : box12112_18_gram366_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram366_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram366_left

def box12112_18_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram366_left 0 0 2 3 (55621064630406) false).map Grid.toRows)
def box12112_18_gram367_left : Option (Grid 12) := box12112_18_gram367_leftRows.map Grid.ofRows
theorem box12112_18_gram367_left_eq : splitChild? row12112Orientation.signs box12112_18_gram366_left 0 0 2 3 (55621064630406) false = box12112_18_gram367_left := by decide +kernel

def box12112_18_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram366_left 0 0 2 3 (55621064630406) true).map Grid.toRows)
def box12112_18_gram367_right : Option (Grid 12) := box12112_18_gram367_rightRows.map Grid.ofRows
theorem box12112_18_gram367_right_eq : splitChild? row12112Orientation.signs box12112_18_gram366_left 0 0 2 3 (55621064630406) true = box12112_18_gram367_right := by decide +kernel

def box12112_18_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram367_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_18_gram375_run0 : Option (Grid 12) := box12112_18_gram375_run0Rows.map Grid.ofRows
theorem box12112_18_gram375_run0_eq : (box12112_18_gram367_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_18_gram375_run0 := by decide +kernel

theorem box12112_18_gram375_run : box12112_18_gram367_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_18_gram375_run0 :=
  box12112_18_gram375_run0_eq

def box12112_18_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram375_run0 0 0 3 6 (-7061931244108) false).map Grid.toRows)
def box12112_18_gram375_left : Option (Grid 12) := box12112_18_gram375_leftRows.map Grid.ofRows
theorem box12112_18_gram375_left_eq : splitChild? row12112Orientation.signs box12112_18_gram375_run0 0 0 3 6 (-7061931244108) false = box12112_18_gram375_left := by decide +kernel

def box12112_18_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram375_run0 0 0 3 6 (-7061931244108) true).map Grid.toRows)
def box12112_18_gram375_right : Option (Grid 12) := box12112_18_gram375_rightRows.map Grid.ofRows
theorem box12112_18_gram375_right_eq : splitChild? row12112Orientation.signs box12112_18_gram375_run0 0 0 3 6 (-7061931244108) true = box12112_18_gram375_right := by decide +kernel

theorem box12112_18_gram470_run : box12112_18_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram0_right

def box12112_18_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_right 0 0 3 6 (112026655143937) false).map Grid.toRows)
def box12112_18_gram470_left : Option (Grid 12) := box12112_18_gram470_leftRows.map Grid.ofRows
theorem box12112_18_gram470_left_eq : splitChild? row12112Orientation.signs box12112_18_gram0_right 0 0 3 6 (112026655143937) false = box12112_18_gram470_left := by decide +kernel

def box12112_18_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram0_right 0 0 3 6 (112026655143937) true).map Grid.toRows)
def box12112_18_gram470_right : Option (Grid 12) := box12112_18_gram470_rightRows.map Grid.ofRows
theorem box12112_18_gram470_right_eq : splitChild? row12112Orientation.signs box12112_18_gram0_right 0 0 3 6 (112026655143937) true = box12112_18_gram470_right := by decide +kernel

theorem box12112_18_gram471_run : box12112_18_gram470_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram470_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram470_left

def box12112_18_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram470_left 0 0 2 8 (-115307465558144) false).map Grid.toRows)
def box12112_18_gram471_left : Option (Grid 12) := box12112_18_gram471_leftRows.map Grid.ofRows
theorem box12112_18_gram471_left_eq : splitChild? row12112Orientation.signs box12112_18_gram470_left 0 0 2 8 (-115307465558144) false = box12112_18_gram471_left := by decide +kernel

def box12112_18_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram470_left 0 0 2 8 (-115307465558144) true).map Grid.toRows)
def box12112_18_gram471_right : Option (Grid 12) := box12112_18_gram471_rightRows.map Grid.ofRows
theorem box12112_18_gram471_right_eq : splitChild? row12112Orientation.signs box12112_18_gram470_left 0 0 2 8 (-115307465558144) true = box12112_18_gram471_right := by decide +kernel

def box12112_18_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram471_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_18_gram472_run0 : Option (Grid 12) := box12112_18_gram472_run0Rows.map Grid.ofRows
theorem box12112_18_gram472_run0_eq : (box12112_18_gram471_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_18_gram472_run0 := by decide +kernel

theorem box12112_18_gram472_run : box12112_18_gram471_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_18_gram472_run0 :=
  box12112_18_gram472_run0_eq

def box12112_18_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram472_run0 0 0 2 3 (77768936429021) false).map Grid.toRows)
def box12112_18_gram472_left : Option (Grid 12) := box12112_18_gram472_leftRows.map Grid.ofRows
theorem box12112_18_gram472_left_eq : splitChild? row12112Orientation.signs box12112_18_gram472_run0 0 0 2 3 (77768936429021) false = box12112_18_gram472_left := by decide +kernel

def box12112_18_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram472_run0 0 0 2 3 (77768936429021) true).map Grid.toRows)
def box12112_18_gram472_right : Option (Grid 12) := box12112_18_gram472_rightRows.map Grid.ofRows
theorem box12112_18_gram472_right_eq : splitChild? row12112Orientation.signs box12112_18_gram472_run0 0 0 2 3 (77768936429021) true = box12112_18_gram472_right := by decide +kernel

theorem box12112_18_gram473_run : box12112_18_gram472_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram472_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram472_left

def box12112_18_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram472_left 0 0 3 6 (64391220588719) false).map Grid.toRows)
def box12112_18_gram473_left : Option (Grid 12) := box12112_18_gram473_leftRows.map Grid.ofRows
theorem box12112_18_gram473_left_eq : splitChild? row12112Orientation.signs box12112_18_gram472_left 0 0 3 6 (64391220588719) false = box12112_18_gram473_left := by decide +kernel

def box12112_18_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram472_left 0 0 3 6 (64391220588719) true).map Grid.toRows)
def box12112_18_gram473_right : Option (Grid 12) := box12112_18_gram473_rightRows.map Grid.ofRows
theorem box12112_18_gram473_right_eq : splitChild? row12112Orientation.signs box12112_18_gram472_left 0 0 3 6 (64391220588719) true = box12112_18_gram473_right := by decide +kernel

def box12112_18_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram473_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_18_gram474_run0 : Option (Grid 12) := box12112_18_gram474_run0Rows.map Grid.ofRows
theorem box12112_18_gram474_run0_eq : (box12112_18_gram473_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_18_gram474_run0 := by decide +kernel

theorem box12112_18_gram474_run : box12112_18_gram473_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_18_gram474_run0 :=
  box12112_18_gram474_run0_eq

def box12112_18_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_run0 0 0 2 8 (-161302494906259) false).map Grid.toRows)
def box12112_18_gram474_left : Option (Grid 12) := box12112_18_gram474_leftRows.map Grid.ofRows
theorem box12112_18_gram474_left_eq : splitChild? row12112Orientation.signs box12112_18_gram474_run0 0 0 2 8 (-161302494906259) false = box12112_18_gram474_left := by decide +kernel

def box12112_18_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_run0 0 0 2 8 (-161302494906259) true).map Grid.toRows)
def box12112_18_gram474_right : Option (Grid 12) := box12112_18_gram474_rightRows.map Grid.ofRows
theorem box12112_18_gram474_right_eq : splitChild? row12112Orientation.signs box12112_18_gram474_run0 0 0 2 8 (-161302494906259) true = box12112_18_gram474_right := by decide +kernel

theorem box12112_18_gram500_run : box12112_18_gram474_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram474_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram474_right

def box12112_18_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_right 0 0 2 3 (50543171645467) false).map Grid.toRows)
def box12112_18_gram500_left : Option (Grid 12) := box12112_18_gram500_leftRows.map Grid.ofRows
theorem box12112_18_gram500_left_eq : splitChild? row12112Orientation.signs box12112_18_gram474_right 0 0 2 3 (50543171645467) false = box12112_18_gram500_left := by decide +kernel

def box12112_18_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_right 0 0 2 3 (50543171645467) true).map Grid.toRows)
def box12112_18_gram500_right : Option (Grid 12) := box12112_18_gram500_rightRows.map Grid.ofRows
theorem box12112_18_gram500_right_eq : splitChild? row12112Orientation.signs box12112_18_gram474_right 0 0 2 3 (50543171645467) true = box12112_18_gram500_right := by decide +kernel

def box12112_18_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram500_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_18_gram546_run0 : Option (Grid 12) := box12112_18_gram546_run0Rows.map Grid.ofRows
theorem box12112_18_gram546_run0_eq : (box12112_18_gram500_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_18_gram546_run0 := by decide +kernel

theorem box12112_18_gram546_run : box12112_18_gram500_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_18_gram546_run0 :=
  box12112_18_gram546_run0_eq

def box12112_18_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram546_run0 0 0 3 6 (40573503311110) false).map Grid.toRows)
def box12112_18_gram546_left : Option (Grid 12) := box12112_18_gram546_leftRows.map Grid.ofRows
theorem box12112_18_gram546_left_eq : splitChild? row12112Orientation.signs box12112_18_gram546_run0 0 0 3 6 (40573503311110) false = box12112_18_gram546_left := by decide +kernel

def box12112_18_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram546_run0 0 0 3 6 (40573503311110) true).map Grid.toRows)
def box12112_18_gram546_right : Option (Grid 12) := box12112_18_gram546_rightRows.map Grid.ofRows
theorem box12112_18_gram546_right_eq : splitChild? row12112Orientation.signs box12112_18_gram546_run0 0 0 3 6 (40573503311110) true = box12112_18_gram546_right := by decide +kernel

def box12112_18_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram473_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_18_gram593_run0 : Option (Grid 12) := box12112_18_gram593_run0Rows.map Grid.ofRows
theorem box12112_18_gram593_run0_eq : (box12112_18_gram473_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_18_gram593_run0 := by decide +kernel

theorem box12112_18_gram593_run : box12112_18_gram473_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_18_gram593_run0 :=
  box12112_18_gram593_run0_eq

def box12112_18_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram593_run0 0 0 2 8 (-161302494906259) false).map Grid.toRows)
def box12112_18_gram593_left : Option (Grid 12) := box12112_18_gram593_leftRows.map Grid.ofRows
theorem box12112_18_gram593_left_eq : splitChild? row12112Orientation.signs box12112_18_gram593_run0 0 0 2 8 (-161302494906259) false = box12112_18_gram593_left := by decide +kernel

def box12112_18_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram593_run0 0 0 2 8 (-161302494906259) true).map Grid.toRows)
def box12112_18_gram593_right : Option (Grid 12) := box12112_18_gram593_rightRows.map Grid.ofRows
theorem box12112_18_gram593_right_eq : splitChild? row12112Orientation.signs box12112_18_gram593_run0 0 0 2 8 (-161302494906259) true = box12112_18_gram593_right := by decide +kernel

def box12112_18_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram471_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_18_gram657_run0 : Option (Grid 12) := box12112_18_gram657_run0Rows.map Grid.ofRows
theorem box12112_18_gram657_run0_eq : (box12112_18_gram471_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_18_gram657_run0 := by decide +kernel

theorem box12112_18_gram657_run : box12112_18_gram471_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_18_gram657_run0 :=
  box12112_18_gram657_run0_eq

def box12112_18_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram657_run0 0 0 2 3 (88093790883222) false).map Grid.toRows)
def box12112_18_gram657_left : Option (Grid 12) := box12112_18_gram657_leftRows.map Grid.ofRows
theorem box12112_18_gram657_left_eq : splitChild? row12112Orientation.signs box12112_18_gram657_run0 0 0 2 3 (88093790883222) false = box12112_18_gram657_left := by decide +kernel

def box12112_18_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram657_run0 0 0 2 3 (88093790883222) true).map Grid.toRows)
def box12112_18_gram657_right : Option (Grid 12) := box12112_18_gram657_rightRows.map Grid.ofRows
theorem box12112_18_gram657_right_eq : splitChild? row12112Orientation.signs box12112_18_gram657_run0 0 0 2 3 (88093790883222) true = box12112_18_gram657_right := by decide +kernel

theorem box12112_18_gram658_run : box12112_18_gram657_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram657_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram657_left

def box12112_18_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram657_left 0 0 3 6 (64391220588719) false).map Grid.toRows)
def box12112_18_gram658_left : Option (Grid 12) := box12112_18_gram658_leftRows.map Grid.ofRows
theorem box12112_18_gram658_left_eq : splitChild? row12112Orientation.signs box12112_18_gram657_left 0 0 3 6 (64391220588719) false = box12112_18_gram658_left := by decide +kernel

def box12112_18_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram657_left 0 0 3 6 (64391220588719) true).map Grid.toRows)
def box12112_18_gram658_right : Option (Grid 12) := box12112_18_gram658_rightRows.map Grid.ofRows
theorem box12112_18_gram658_right_eq : splitChild? row12112Orientation.signs box12112_18_gram657_left 0 0 3 6 (64391220588719) true = box12112_18_gram658_right := by decide +kernel

def box12112_18_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram657_right.bind (run row12112Orientation.signs 17 0x32102130421032102130321021303210213032102130612032104253603272302130))).map Grid.toRows)
def box12112_18_gram731_run0 : Option (Grid 12) := box12112_18_gram731_run0Rows.map Grid.ofRows
theorem box12112_18_gram731_run0_eq : (box12112_18_gram657_right.bind (run row12112Orientation.signs 17 0x32102130421032102130321021303210213032102130612032104253603272302130)) = box12112_18_gram731_run0 := by decide +kernel

theorem box12112_18_gram731_run : box12112_18_gram657_right.bind (run row12112Orientation.signs 17 0x32102130421032102130321021303210213032102130612032104253603272302130) = box12112_18_gram731_run0 :=
  box12112_18_gram731_run0_eq

def box12112_18_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram731_run0 0 0 3 6 (64391220588719) false).map Grid.toRows)
def box12112_18_gram731_left : Option (Grid 12) := box12112_18_gram731_leftRows.map Grid.ofRows
theorem box12112_18_gram731_left_eq : splitChild? row12112Orientation.signs box12112_18_gram731_run0 0 0 3 6 (64391220588719) false = box12112_18_gram731_left := by decide +kernel

def box12112_18_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram731_run0 0 0 3 6 (64391220588719) true).map Grid.toRows)
def box12112_18_gram731_right : Option (Grid 12) := box12112_18_gram731_rightRows.map Grid.ofRows
theorem box12112_18_gram731_right_eq : splitChild? row12112Orientation.signs box12112_18_gram731_run0 0 0 3 6 (64391220588719) true = box12112_18_gram731_right := by decide +kernel

theorem box12112_18_gram780_run : box12112_18_gram470_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram470_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram470_right

def box12112_18_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram470_right 0 0 2 8 (-115307465558144) false).map Grid.toRows)
def box12112_18_gram780_left : Option (Grid 12) := box12112_18_gram780_leftRows.map Grid.ofRows
theorem box12112_18_gram780_left_eq : splitChild? row12112Orientation.signs box12112_18_gram470_right 0 0 2 8 (-115307465558144) false = box12112_18_gram780_left := by decide +kernel

def box12112_18_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram470_right 0 0 2 8 (-115307465558144) true).map Grid.toRows)
def box12112_18_gram780_right : Option (Grid 12) := box12112_18_gram780_rightRows.map Grid.ofRows
theorem box12112_18_gram780_right_eq : splitChild? row12112Orientation.signs box12112_18_gram470_right 0 0 2 8 (-115307465558144) true = box12112_18_gram780_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
