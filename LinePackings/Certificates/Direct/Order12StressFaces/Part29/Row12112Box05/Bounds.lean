module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (204711472905845, 204896190859312)))).map Grid.toRows)
def box12112_5_start : Option (Grid 12) := box12112_5_startRows.map Grid.ofRows
theorem box12112_5_start_eq : (some (angleStart row12112Pattern row12112Cuts (204711472905845, 204896190859312))) = box12112_5_start := by decide +kernel

def box12112_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_start.bind (run row12112Orientation.signs 4 0x3210b38740316320))).map Grid.toRows)
def box12112_5_gram0_run0 : Option (Grid 12) := box12112_5_gram0_run0Rows.map Grid.ofRows
theorem box12112_5_gram0_run0_eq : (box12112_5_start.bind (run row12112Orientation.signs 4 0x3210b38740316320)) = box12112_5_gram0_run0 := by decide +kernel

theorem box12112_5_gram0_run : box12112_5_start.bind (run row12112Orientation.signs 4 0x3210b38740316320) = box12112_5_gram0_run0 :=
  box12112_5_gram0_run0_eq

def box12112_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_run0 0 0 3 6 (11455724772129) false).map Grid.toRows)
def box12112_5_gram0_left : Option (Grid 12) := box12112_5_gram0_leftRows.map Grid.ofRows
theorem box12112_5_gram0_left_eq : splitChild? row12112Orientation.signs box12112_5_gram0_run0 0 0 3 6 (11455724772129) false = box12112_5_gram0_left := by decide +kernel

def box12112_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_run0 0 0 3 6 (11455724772129) true).map Grid.toRows)
def box12112_5_gram0_right : Option (Grid 12) := box12112_5_gram0_rightRows.map Grid.ofRows
theorem box12112_5_gram0_right_eq : splitChild? row12112Orientation.signs box12112_5_gram0_run0 0 0 3 6 (11455724772129) true = box12112_5_gram0_right := by decide +kernel

theorem box12112_5_gram1_run : box12112_5_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram0_left

def box12112_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_left 0 0 3 6 (-85264508271462) false).map Grid.toRows)
def box12112_5_gram1_left : Option (Grid 12) := box12112_5_gram1_leftRows.map Grid.ofRows
theorem box12112_5_gram1_left_eq : splitChild? row12112Orientation.signs box12112_5_gram0_left 0 0 3 6 (-85264508271462) false = box12112_5_gram1_left := by decide +kernel

def box12112_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_left 0 0 3 6 (-85264508271462) true).map Grid.toRows)
def box12112_5_gram1_right : Option (Grid 12) := box12112_5_gram1_rightRows.map Grid.ofRows
theorem box12112_5_gram1_right_eq : splitChild? row12112Orientation.signs box12112_5_gram0_left 0 0 3 6 (-85264508271462) true = box12112_5_gram1_right := by decide +kernel

theorem box12112_5_gram55_run : box12112_5_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram1_right

def box12112_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram1_right 0 0 2 8 (-110593422978630) false).map Grid.toRows)
def box12112_5_gram55_left : Option (Grid 12) := box12112_5_gram55_leftRows.map Grid.ofRows
theorem box12112_5_gram55_left_eq : splitChild? row12112Orientation.signs box12112_5_gram1_right 0 0 2 8 (-110593422978630) false = box12112_5_gram55_left := by decide +kernel

def box12112_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram1_right 0 0 2 8 (-110593422978630) true).map Grid.toRows)
def box12112_5_gram55_right : Option (Grid 12) := box12112_5_gram55_rightRows.map Grid.ofRows
theorem box12112_5_gram55_right_eq : splitChild? row12112Orientation.signs box12112_5_gram1_right 0 0 2 8 (-110593422978630) true = box12112_5_gram55_right := by decide +kernel

def box12112_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280))).map Grid.toRows)
def box12112_5_gram56_run0 : Option (Grid 12) := box12112_5_gram56_run0Rows.map Grid.ofRows
theorem box12112_5_gram56_run0_eq : (box12112_5_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280)) = box12112_5_gram56_run0 := by decide +kernel

theorem box12112_5_gram56_run : box12112_5_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280) = box12112_5_gram56_run0 :=
  box12112_5_gram56_run0_eq

def box12112_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram56_run0 0 0 2 3 (77451856289956) false).map Grid.toRows)
def box12112_5_gram56_left : Option (Grid 12) := box12112_5_gram56_leftRows.map Grid.ofRows
theorem box12112_5_gram56_left_eq : splitChild? row12112Orientation.signs box12112_5_gram56_run0 0 0 2 3 (77451856289956) false = box12112_5_gram56_left := by decide +kernel

def box12112_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram56_run0 0 0 2 3 (77451856289956) true).map Grid.toRows)
def box12112_5_gram56_right : Option (Grid 12) := box12112_5_gram56_rightRows.map Grid.ofRows
theorem box12112_5_gram56_right_eq : splitChild? row12112Orientation.signs box12112_5_gram56_run0 0 0 2 3 (77451856289956) true = box12112_5_gram56_right := by decide +kernel

def box12112_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_5_gram57_run0 : Option (Grid 12) := box12112_5_gram57_run0Rows.map Grid.ofRows
theorem box12112_5_gram57_run0_eq : (box12112_5_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_5_gram57_run0 := by decide +kernel

theorem box12112_5_gram57_run : box12112_5_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_5_gram57_run0 :=
  box12112_5_gram57_run0_eq

def box12112_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram57_run0 0 0 3 6 (-36904391749667) false).map Grid.toRows)
def box12112_5_gram57_left : Option (Grid 12) := box12112_5_gram57_leftRows.map Grid.ofRows
theorem box12112_5_gram57_left_eq : splitChild? row12112Orientation.signs box12112_5_gram57_run0 0 0 3 6 (-36904391749667) false = box12112_5_gram57_left := by decide +kernel

def box12112_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram57_run0 0 0 3 6 (-36904391749667) true).map Grid.toRows)
def box12112_5_gram57_right : Option (Grid 12) := box12112_5_gram57_rightRows.map Grid.ofRows
theorem box12112_5_gram57_right_eq : splitChild? row12112Orientation.signs box12112_5_gram57_run0 0 0 3 6 (-36904391749667) true = box12112_5_gram57_right := by decide +kernel

def box12112_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_5_gram111_run0 : Option (Grid 12) := box12112_5_gram111_run0Rows.map Grid.ofRows
theorem box12112_5_gram111_run0_eq : (box12112_5_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_5_gram111_run0 := by decide +kernel

theorem box12112_5_gram111_run : box12112_5_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_5_gram111_run0 :=
  box12112_5_gram111_run0_eq

def box12112_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_run0 0 0 2 8 (-157744806918971) false).map Grid.toRows)
def box12112_5_gram111_left : Option (Grid 12) := box12112_5_gram111_leftRows.map Grid.ofRows
theorem box12112_5_gram111_left_eq : splitChild? row12112Orientation.signs box12112_5_gram111_run0 0 0 2 8 (-157744806918971) false = box12112_5_gram111_left := by decide +kernel

def box12112_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_run0 0 0 2 8 (-157744806918971) true).map Grid.toRows)
def box12112_5_gram111_right : Option (Grid 12) := box12112_5_gram111_rightRows.map Grid.ofRows
theorem box12112_5_gram111_right_eq : splitChild? row12112Orientation.signs box12112_5_gram111_run0 0 0 2 8 (-157744806918971) true = box12112_5_gram111_right := by decide +kernel

theorem box12112_5_gram143_run : box12112_5_gram111_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram111_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram111_right

def box12112_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_right 0 0 2 3 (46871255693952) false).map Grid.toRows)
def box12112_5_gram143_left : Option (Grid 12) := box12112_5_gram143_leftRows.map Grid.ofRows
theorem box12112_5_gram143_left_eq : splitChild? row12112Orientation.signs box12112_5_gram111_right 0 0 2 3 (46871255693952) false = box12112_5_gram143_left := by decide +kernel

def box12112_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_right 0 0 2 3 (46871255693952) true).map Grid.toRows)
def box12112_5_gram143_right : Option (Grid 12) := box12112_5_gram143_rightRows.map Grid.ofRows
theorem box12112_5_gram143_right_eq : splitChild? row12112Orientation.signs box12112_5_gram111_right 0 0 2 3 (46871255693952) true = box12112_5_gram143_right := by decide +kernel

theorem box12112_5_gram189_run : box12112_5_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram55_right

def box12112_5_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram55_right 0 0 2 3 (82653872390211) false).map Grid.toRows)
def box12112_5_gram189_left : Option (Grid 12) := box12112_5_gram189_leftRows.map Grid.ofRows
theorem box12112_5_gram189_left_eq : splitChild? row12112Orientation.signs box12112_5_gram55_right 0 0 2 3 (82653872390211) false = box12112_5_gram189_left := by decide +kernel

def box12112_5_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram55_right 0 0 2 3 (82653872390211) true).map Grid.toRows)
def box12112_5_gram189_right : Option (Grid 12) := box12112_5_gram189_rightRows.map Grid.ofRows
theorem box12112_5_gram189_right_eq : splitChild? row12112Orientation.signs box12112_5_gram55_right 0 0 2 3 (82653872390211) true = box12112_5_gram189_right := by decide +kernel

def box12112_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram189_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_5_gram190_run0 : Option (Grid 12) := box12112_5_gram190_run0Rows.map Grid.ofRows
theorem box12112_5_gram190_run0_eq : (box12112_5_gram189_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_5_gram190_run0 := by decide +kernel

theorem box12112_5_gram190_run : box12112_5_gram189_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_5_gram190_run0 :=
  box12112_5_gram190_run0_eq

def box12112_5_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram190_run0 0 0 3 6 (-36904391749667) false).map Grid.toRows)
def box12112_5_gram190_left : Option (Grid 12) := box12112_5_gram190_leftRows.map Grid.ofRows
theorem box12112_5_gram190_left_eq : splitChild? row12112Orientation.signs box12112_5_gram190_run0 0 0 3 6 (-36904391749667) false = box12112_5_gram190_left := by decide +kernel

def box12112_5_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram190_run0 0 0 3 6 (-36904391749667) true).map Grid.toRows)
def box12112_5_gram190_right : Option (Grid 12) := box12112_5_gram190_rightRows.map Grid.ofRows
theorem box12112_5_gram190_right_eq : splitChild? row12112Orientation.signs box12112_5_gram190_run0 0 0 3 6 (-36904391749667) true = box12112_5_gram190_right := by decide +kernel

theorem box12112_5_gram278_run : box12112_5_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram0_right

def box12112_5_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_right 0 0 3 6 (108175957815720) false).map Grid.toRows)
def box12112_5_gram278_left : Option (Grid 12) := box12112_5_gram278_leftRows.map Grid.ofRows
theorem box12112_5_gram278_left_eq : splitChild? row12112Orientation.signs box12112_5_gram0_right 0 0 3 6 (108175957815720) false = box12112_5_gram278_left := by decide +kernel

def box12112_5_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram0_right 0 0 3 6 (108175957815720) true).map Grid.toRows)
def box12112_5_gram278_right : Option (Grid 12) := box12112_5_gram278_rightRows.map Grid.ofRows
theorem box12112_5_gram278_right_eq : splitChild? row12112Orientation.signs box12112_5_gram0_right 0 0 3 6 (108175957815720) true = box12112_5_gram278_right := by decide +kernel

theorem box12112_5_gram279_run : box12112_5_gram278_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram278_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram278_left

def box12112_5_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram278_left 0 0 2 8 (-110593422978630) false).map Grid.toRows)
def box12112_5_gram279_left : Option (Grid 12) := box12112_5_gram279_leftRows.map Grid.ofRows
theorem box12112_5_gram279_left_eq : splitChild? row12112Orientation.signs box12112_5_gram278_left 0 0 2 8 (-110593422978630) false = box12112_5_gram279_left := by decide +kernel

def box12112_5_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram278_left 0 0 2 8 (-110593422978630) true).map Grid.toRows)
def box12112_5_gram279_right : Option (Grid 12) := box12112_5_gram279_rightRows.map Grid.ofRows
theorem box12112_5_gram279_right_eq : splitChild? row12112Orientation.signs box12112_5_gram278_left 0 0 2 8 (-110593422978630) true = box12112_5_gram279_right := by decide +kernel

theorem box12112_5_gram280_run : box12112_5_gram279_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram279_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram279_left

def box12112_5_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram279_left 0 0 2 3 (77451856289956) false).map Grid.toRows)
def box12112_5_gram280_left : Option (Grid 12) := box12112_5_gram280_leftRows.map Grid.ofRows
theorem box12112_5_gram280_left_eq : splitChild? row12112Orientation.signs box12112_5_gram279_left 0 0 2 3 (77451856289956) false = box12112_5_gram280_left := by decide +kernel

def box12112_5_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram279_left 0 0 2 3 (77451856289956) true).map Grid.toRows)
def box12112_5_gram280_right : Option (Grid 12) := box12112_5_gram280_rightRows.map Grid.ofRows
theorem box12112_5_gram280_right_eq : splitChild? row12112Orientation.signs box12112_5_gram279_left 0 0 2 3 (77451856289956) true = box12112_5_gram280_right := by decide +kernel

theorem box12112_5_gram281_run : box12112_5_gram280_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram280_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram280_left

def box12112_5_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram280_left 0 0 3 6 (59815841293924) false).map Grid.toRows)
def box12112_5_gram281_left : Option (Grid 12) := box12112_5_gram281_leftRows.map Grid.ofRows
theorem box12112_5_gram281_left_eq : splitChild? row12112Orientation.signs box12112_5_gram280_left 0 0 3 6 (59815841293924) false = box12112_5_gram281_left := by decide +kernel

def box12112_5_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram280_left 0 0 3 6 (59815841293924) true).map Grid.toRows)
def box12112_5_gram281_right : Option (Grid 12) := box12112_5_gram281_rightRows.map Grid.ofRows
theorem box12112_5_gram281_right_eq : splitChild? row12112Orientation.signs box12112_5_gram280_left 0 0 3 6 (59815841293924) true = box12112_5_gram281_right := by decide +kernel

def box12112_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram281_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_5_gram282_run0 : Option (Grid 12) := box12112_5_gram282_run0Rows.map Grid.ofRows
theorem box12112_5_gram282_run0_eq : (box12112_5_gram281_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_5_gram282_run0 := by decide +kernel

theorem box12112_5_gram282_run : box12112_5_gram281_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_5_gram282_run0 :=
  box12112_5_gram282_run0_eq

def box12112_5_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram282_run0 0 0 2 8 (-157744806918971) false).map Grid.toRows)
def box12112_5_gram282_left : Option (Grid 12) := box12112_5_gram282_leftRows.map Grid.ofRows
theorem box12112_5_gram282_left_eq : splitChild? row12112Orientation.signs box12112_5_gram282_run0 0 0 2 8 (-157744806918971) false = box12112_5_gram282_left := by decide +kernel

def box12112_5_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram282_run0 0 0 2 8 (-157744806918971) true).map Grid.toRows)
def box12112_5_gram282_right : Option (Grid 12) := box12112_5_gram282_rightRows.map Grid.ofRows
theorem box12112_5_gram282_right_eq : splitChild? row12112Orientation.signs box12112_5_gram282_run0 0 0 2 8 (-157744806918971) true = box12112_5_gram282_right := by decide +kernel

def box12112_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram279_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_5_gram395_run0 : Option (Grid 12) := box12112_5_gram395_run0Rows.map Grid.ofRows
theorem box12112_5_gram395_run0_eq : (box12112_5_gram279_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_5_gram395_run0 := by decide +kernel

theorem box12112_5_gram395_run : box12112_5_gram279_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_5_gram395_run0 :=
  box12112_5_gram395_run0_eq

def box12112_5_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram395_run0 0 0 2 3 (82819793119444) false).map Grid.toRows)
def box12112_5_gram395_left : Option (Grid 12) := box12112_5_gram395_leftRows.map Grid.ofRows
theorem box12112_5_gram395_left_eq : splitChild? row12112Orientation.signs box12112_5_gram395_run0 0 0 2 3 (82819793119444) false = box12112_5_gram395_left := by decide +kernel

def box12112_5_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram395_run0 0 0 2 3 (82819793119444) true).map Grid.toRows)
def box12112_5_gram395_right : Option (Grid 12) := box12112_5_gram395_rightRows.map Grid.ofRows
theorem box12112_5_gram395_right_eq : splitChild? row12112Orientation.signs box12112_5_gram395_run0 0 0 2 3 (82819793119444) true = box12112_5_gram395_right := by decide +kernel

theorem box12112_5_gram452_run : box12112_5_gram278_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram278_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram278_right

def box12112_5_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram278_right 0 0 2 8 (-110593422978630) false).map Grid.toRows)
def box12112_5_gram452_left : Option (Grid 12) := box12112_5_gram452_leftRows.map Grid.ofRows
theorem box12112_5_gram452_left_eq : splitChild? row12112Orientation.signs box12112_5_gram278_right 0 0 2 8 (-110593422978630) false = box12112_5_gram452_left := by decide +kernel

def box12112_5_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram278_right 0 0 2 8 (-110593422978630) true).map Grid.toRows)
def box12112_5_gram452_right : Option (Grid 12) := box12112_5_gram452_rightRows.map Grid.ofRows
theorem box12112_5_gram452_right_eq : splitChild? row12112Orientation.signs box12112_5_gram278_right 0 0 2 8 (-110593422978630) true = box12112_5_gram452_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
