module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (203787883138514, 203972601091980)))).map Grid.toRows)
def box12112_0_start : Option (Grid 12) := box12112_0_startRows.map Grid.ofRows
theorem box12112_0_start_eq : (some (angleStart row12112Pattern row12112Cuts (203787883138514, 203972601091980))) = box12112_0_start := by decide +kernel

def box12112_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_start.bind (run row12112Orientation.signs 3 0x3210b3874031))).map Grid.toRows)
def box12112_0_gram0_run0 : Option (Grid 12) := box12112_0_gram0_run0Rows.map Grid.ofRows
theorem box12112_0_gram0_run0_eq : (box12112_0_start.bind (run row12112Orientation.signs 3 0x3210b3874031)) = box12112_0_gram0_run0 := by decide +kernel

theorem box12112_0_gram0_run : box12112_0_start.bind (run row12112Orientation.signs 3 0x3210b3874031) = box12112_0_gram0_run0 :=
  box12112_0_gram0_run0_eq

def box12112_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_run0 0 0 3 6 (9464931815219) false).map Grid.toRows)
def box12112_0_gram0_left : Option (Grid 12) := box12112_0_gram0_leftRows.map Grid.ofRows
theorem box12112_0_gram0_left_eq : splitChild? row12112Orientation.signs box12112_0_gram0_run0 0 0 3 6 (9464931815219) false = box12112_0_gram0_left := by decide +kernel

def box12112_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_run0 0 0 3 6 (9464931815219) true).map Grid.toRows)
def box12112_0_gram0_right : Option (Grid 12) := box12112_0_gram0_rightRows.map Grid.ofRows
theorem box12112_0_gram0_right_eq : splitChild? row12112Orientation.signs box12112_0_gram0_run0 0 0 3 6 (9464931815219) true = box12112_0_gram0_right := by decide +kernel

theorem box12112_0_gram1_run : box12112_0_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram0_left

def box12112_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_left 0 0 3 6 (-87788902823161) false).map Grid.toRows)
def box12112_0_gram1_left : Option (Grid 12) := box12112_0_gram1_leftRows.map Grid.ofRows
theorem box12112_0_gram1_left_eq : splitChild? row12112Orientation.signs box12112_0_gram0_left 0 0 3 6 (-87788902823161) false = box12112_0_gram1_left := by decide +kernel

def box12112_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_left 0 0 3 6 (-87788902823161) true).map Grid.toRows)
def box12112_0_gram1_right : Option (Grid 12) := box12112_0_gram1_rightRows.map Grid.ofRows
theorem box12112_0_gram1_right_eq : splitChild? row12112Orientation.signs box12112_0_gram0_left 0 0 3 6 (-87788902823161) true = box12112_0_gram1_right := by decide +kernel

theorem box12112_0_gram55_run : box12112_0_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram1_right

def box12112_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram1_right 0 0 2 8 (-108791239582945) false).map Grid.toRows)
def box12112_0_gram55_left : Option (Grid 12) := box12112_0_gram55_leftRows.map Grid.ofRows
theorem box12112_0_gram55_left_eq : splitChild? row12112Orientation.signs box12112_0_gram1_right 0 0 2 8 (-108791239582945) false = box12112_0_gram55_left := by decide +kernel

def box12112_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram1_right 0 0 2 8 (-108791239582945) true).map Grid.toRows)
def box12112_0_gram55_right : Option (Grid 12) := box12112_0_gram55_rightRows.map Grid.ofRows
theorem box12112_0_gram55_right_eq : splitChild? row12112Orientation.signs box12112_0_gram1_right 0 0 2 8 (-108791239582945) true = box12112_0_gram55_right := by decide +kernel

def box12112_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram55_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_0_gram56_run0 : Option (Grid 12) := box12112_0_gram56_run0Rows.map Grid.ofRows
theorem box12112_0_gram56_run0_eq : (box12112_0_gram55_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_0_gram56_run0 := by decide +kernel

theorem box12112_0_gram56_run : box12112_0_gram55_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_0_gram56_run0 :=
  box12112_0_gram56_run0_eq

def box12112_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram56_run0 0 0 2 3 (77247755488717) false).map Grid.toRows)
def box12112_0_gram56_left : Option (Grid 12) := box12112_0_gram56_leftRows.map Grid.ofRows
theorem box12112_0_gram56_left_eq : splitChild? row12112Orientation.signs box12112_0_gram56_run0 0 0 2 3 (77247755488717) false = box12112_0_gram56_left := by decide +kernel

def box12112_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram56_run0 0 0 2 3 (77247755488717) true).map Grid.toRows)
def box12112_0_gram56_right : Option (Grid 12) := box12112_0_gram56_rightRows.map Grid.ofRows
theorem box12112_0_gram56_right_eq : splitChild? row12112Orientation.signs box12112_0_gram56_run0 0 0 2 3 (77247755488717) true = box12112_0_gram56_right := by decide +kernel

def box12112_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_0_gram57_run0 : Option (Grid 12) := box12112_0_gram57_run0Rows.map Grid.ofRows
theorem box12112_0_gram57_run0_eq : (box12112_0_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_0_gram57_run0 := by decide +kernel

theorem box12112_0_gram57_run : box12112_0_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_0_gram57_run0 :=
  box12112_0_gram57_run0_eq

def box12112_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram57_run0 0 0 3 6 (-39161985503971) false).map Grid.toRows)
def box12112_0_gram57_left : Option (Grid 12) := box12112_0_gram57_leftRows.map Grid.ofRows
theorem box12112_0_gram57_left_eq : splitChild? row12112Orientation.signs box12112_0_gram57_run0 0 0 3 6 (-39161985503971) false = box12112_0_gram57_left := by decide +kernel

def box12112_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram57_run0 0 0 3 6 (-39161985503971) true).map Grid.toRows)
def box12112_0_gram57_right : Option (Grid 12) := box12112_0_gram57_rightRows.map Grid.ofRows
theorem box12112_0_gram57_right_eq : splitChild? row12112Orientation.signs box12112_0_gram57_run0 0 0 3 6 (-39161985503971) true = box12112_0_gram57_right := by decide +kernel

def box12112_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram57_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
def box12112_0_gram99_run0 : Option (Grid 12) := box12112_0_gram99_run0Rows.map Grid.ofRows
theorem box12112_0_gram99_run0_eq : (box12112_0_gram57_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_0_gram99_run0 := by decide +kernel

theorem box12112_0_gram99_run : box12112_0_gram57_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_0_gram99_run0 :=
  box12112_0_gram99_run0_eq

def box12112_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram99_run0 0 0 2 8 (-156381920337463) false).map Grid.toRows)
def box12112_0_gram99_left : Option (Grid 12) := box12112_0_gram99_leftRows.map Grid.ofRows
theorem box12112_0_gram99_left_eq : splitChild? row12112Orientation.signs box12112_0_gram99_run0 0 0 2 8 (-156381920337463) false = box12112_0_gram99_left := by decide +kernel

def box12112_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram99_run0 0 0 2 8 (-156381920337463) true).map Grid.toRows)
def box12112_0_gram99_right : Option (Grid 12) := box12112_0_gram99_rightRows.map Grid.ofRows
theorem box12112_0_gram99_right_eq : splitChild? row12112Orientation.signs box12112_0_gram99_run0 0 0 2 8 (-156381920337463) true = box12112_0_gram99_right := by decide +kernel

theorem box12112_0_gram131_run : box12112_0_gram99_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram99_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram99_right

def box12112_0_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram99_right 0 0 2 3 (45428816781313) false).map Grid.toRows)
def box12112_0_gram131_left : Option (Grid 12) := box12112_0_gram131_leftRows.map Grid.ofRows
theorem box12112_0_gram131_left_eq : splitChild? row12112Orientation.signs box12112_0_gram99_right 0 0 2 3 (45428816781313) false = box12112_0_gram131_left := by decide +kernel

def box12112_0_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram99_right 0 0 2 3 (45428816781313) true).map Grid.toRows)
def box12112_0_gram131_right : Option (Grid 12) := box12112_0_gram131_rightRows.map Grid.ofRows
theorem box12112_0_gram131_right_eq : splitChild? row12112Orientation.signs box12112_0_gram99_right 0 0 2 3 (45428816781313) true = box12112_0_gram131_right := by decide +kernel

theorem box12112_0_gram167_run : box12112_0_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram55_right

def box12112_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram55_right 0 0 2 3 (80642987213399) false).map Grid.toRows)
def box12112_0_gram167_left : Option (Grid 12) := box12112_0_gram167_leftRows.map Grid.ofRows
theorem box12112_0_gram167_left_eq : splitChild? row12112Orientation.signs box12112_0_gram55_right 0 0 2 3 (80642987213399) false = box12112_0_gram167_left := by decide +kernel

def box12112_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram55_right 0 0 2 3 (80642987213399) true).map Grid.toRows)
def box12112_0_gram167_right : Option (Grid 12) := box12112_0_gram167_rightRows.map Grid.ofRows
theorem box12112_0_gram167_right_eq : splitChild? row12112Orientation.signs box12112_0_gram55_right 0 0 2 3 (80642987213399) true = box12112_0_gram167_right := by decide +kernel

theorem box12112_0_gram236_run : box12112_0_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram0_right

def box12112_0_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_right 0 0 3 6 (106718766453599) false).map Grid.toRows)
def box12112_0_gram236_left : Option (Grid 12) := box12112_0_gram236_leftRows.map Grid.ofRows
theorem box12112_0_gram236_left_eq : splitChild? row12112Orientation.signs box12112_0_gram0_right 0 0 3 6 (106718766453599) false = box12112_0_gram236_left := by decide +kernel

def box12112_0_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram0_right 0 0 3 6 (106718766453599) true).map Grid.toRows)
def box12112_0_gram236_right : Option (Grid 12) := box12112_0_gram236_rightRows.map Grid.ofRows
theorem box12112_0_gram236_right_eq : splitChild? row12112Orientation.signs box12112_0_gram0_right 0 0 3 6 (106718766453599) true = box12112_0_gram236_right := by decide +kernel

theorem box12112_0_gram237_run : box12112_0_gram236_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram236_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram236_left

def box12112_0_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram236_left 0 0 2 8 (-108791239582945) false).map Grid.toRows)
def box12112_0_gram237_left : Option (Grid 12) := box12112_0_gram237_leftRows.map Grid.ofRows
theorem box12112_0_gram237_left_eq : splitChild? row12112Orientation.signs box12112_0_gram236_left 0 0 2 8 (-108791239582945) false = box12112_0_gram237_left := by decide +kernel

def box12112_0_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram236_left 0 0 2 8 (-108791239582945) true).map Grid.toRows)
def box12112_0_gram237_right : Option (Grid 12) := box12112_0_gram237_rightRows.map Grid.ofRows
theorem box12112_0_gram237_right_eq : splitChild? row12112Orientation.signs box12112_0_gram236_left 0 0 2 8 (-108791239582945) true = box12112_0_gram237_right := by decide +kernel

theorem box12112_0_gram238_run : box12112_0_gram237_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram237_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram237_left

def box12112_0_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram237_left 0 0 2 3 (77247755488717) false).map Grid.toRows)
def box12112_0_gram238_left : Option (Grid 12) := box12112_0_gram238_leftRows.map Grid.ofRows
theorem box12112_0_gram238_left_eq : splitChild? row12112Orientation.signs box12112_0_gram237_left 0 0 2 3 (77247755488717) false = box12112_0_gram238_left := by decide +kernel

def box12112_0_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram237_left 0 0 2 3 (77247755488717) true).map Grid.toRows)
def box12112_0_gram238_right : Option (Grid 12) := box12112_0_gram238_rightRows.map Grid.ofRows
theorem box12112_0_gram238_right_eq : splitChild? row12112Orientation.signs box12112_0_gram237_left 0 0 2 3 (77247755488717) true = box12112_0_gram238_right := by decide +kernel

theorem box12112_0_gram239_run : box12112_0_gram238_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram238_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram238_left

def box12112_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram238_left 0 0 3 6 (58091849134409) false).map Grid.toRows)
def box12112_0_gram239_left : Option (Grid 12) := box12112_0_gram239_leftRows.map Grid.ofRows
theorem box12112_0_gram239_left_eq : splitChild? row12112Orientation.signs box12112_0_gram238_left 0 0 3 6 (58091849134409) false = box12112_0_gram239_left := by decide +kernel

def box12112_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram238_left 0 0 3 6 (58091849134409) true).map Grid.toRows)
def box12112_0_gram239_right : Option (Grid 12) := box12112_0_gram239_rightRows.map Grid.ofRows
theorem box12112_0_gram239_right_eq : splitChild? row12112Orientation.signs box12112_0_gram238_left 0 0 3 6 (58091849134409) true = box12112_0_gram239_right := by decide +kernel

def box12112_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram239_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_0_gram240_run0 : Option (Grid 12) := box12112_0_gram240_run0Rows.map Grid.ofRows
theorem box12112_0_gram240_run0_eq : (box12112_0_gram239_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_0_gram240_run0 := by decide +kernel

theorem box12112_0_gram240_run : box12112_0_gram239_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_0_gram240_run0 :=
  box12112_0_gram240_run0_eq

def box12112_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram240_run0 0 0 2 8 (-156381920337463) false).map Grid.toRows)
def box12112_0_gram240_left : Option (Grid 12) := box12112_0_gram240_leftRows.map Grid.ofRows
theorem box12112_0_gram240_left_eq : splitChild? row12112Orientation.signs box12112_0_gram240_run0 0 0 2 8 (-156381920337463) false = box12112_0_gram240_left := by decide +kernel

def box12112_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram240_run0 0 0 2 8 (-156381920337463) true).map Grid.toRows)
def box12112_0_gram240_right : Option (Grid 12) := box12112_0_gram240_rightRows.map Grid.ofRows
theorem box12112_0_gram240_right_eq : splitChild? row12112Orientation.signs box12112_0_gram240_run0 0 0 2 8 (-156381920337463) true = box12112_0_gram240_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
