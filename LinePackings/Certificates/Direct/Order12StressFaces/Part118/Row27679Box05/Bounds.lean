module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27679_5_start : Option (Grid 12) := box27679_5_startRows.map Grid.ofRows
theorem box27679_5_start_eq : (some (angleStart row27679Pattern row27679Cuts (205635062673177, 206004498580110))) = box27679_5_start := by decide +kernel

def box27679_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_start.bind (run row27679Orientation.signs 9 0x321021303210213032102130756371638531))).map Grid.toRows)
def box27679_5_gram0_run0 : Option (Grid 12) := box27679_5_gram0_run0Rows.map Grid.ofRows
theorem box27679_5_gram0_run0_eq : (box27679_5_start.bind (run row27679Orientation.signs 9 0x321021303210213032102130756371638531)) = box27679_5_gram0_run0 := by decide +kernel

theorem box27679_5_gram0_run : box27679_5_start.bind (run row27679Orientation.signs 9 0x321021303210213032102130756371638531) = box27679_5_gram0_run0 :=
  box27679_5_gram0_run0_eq

def box27679_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram0_run0 0 0 1 7 (-100682575136052) false).map Grid.toRows)
def box27679_5_gram0_left : Option (Grid 12) := box27679_5_gram0_leftRows.map Grid.ofRows
theorem box27679_5_gram0_left_eq : splitChild? row27679Orientation.signs box27679_5_gram0_run0 0 0 1 7 (-100682575136052) false = box27679_5_gram0_left := by decide +kernel

def box27679_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram0_run0 0 0 1 7 (-100682575136052) true).map Grid.toRows)
def box27679_5_gram0_right : Option (Grid 12) := box27679_5_gram0_rightRows.map Grid.ofRows
theorem box27679_5_gram0_right_eq : splitChild? row27679Orientation.signs box27679_5_gram0_run0 0 0 1 7 (-100682575136052) true = box27679_5_gram0_right := by decide +kernel

def box27679_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram0_left.bind (run row27679Orientation.signs 2 0x91748271))).map Grid.toRows)
def box27679_5_gram1_run0 : Option (Grid 12) := box27679_5_gram1_run0Rows.map Grid.ofRows
theorem box27679_5_gram1_run0_eq : (box27679_5_gram0_left.bind (run row27679Orientation.signs 2 0x91748271)) = box27679_5_gram1_run0 := by decide +kernel

theorem box27679_5_gram1_run : box27679_5_gram0_left.bind (run row27679Orientation.signs 2 0x91748271) = box27679_5_gram1_run0 :=
  box27679_5_gram1_run0_eq

def box27679_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram1_run0 0 0 3 4 (125253412774622) false).map Grid.toRows)
def box27679_5_gram1_left : Option (Grid 12) := box27679_5_gram1_leftRows.map Grid.ofRows
theorem box27679_5_gram1_left_eq : splitChild? row27679Orientation.signs box27679_5_gram1_run0 0 0 3 4 (125253412774622) false = box27679_5_gram1_left := by decide +kernel

def box27679_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram1_run0 0 0 3 4 (125253412774622) true).map Grid.toRows)
def box27679_5_gram1_right : Option (Grid 12) := box27679_5_gram1_rightRows.map Grid.ofRows
theorem box27679_5_gram1_right_eq : splitChild? row27679Orientation.signs box27679_5_gram1_run0 0 0 3 4 (125253412774622) true = box27679_5_gram1_right := by decide +kernel

def box27679_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_5_gram13_run0 : Option (Grid 12) := box27679_5_gram13_run0Rows.map Grid.ofRows
theorem box27679_5_gram13_run0_eq : (box27679_5_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_5_gram13_run0 := by decide +kernel

theorem box27679_5_gram13_run : box27679_5_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_5_gram13_run0 :=
  box27679_5_gram13_run0_eq

def box27679_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram13_run0 0 0 1 7 (-141532085585235) false).map Grid.toRows)
def box27679_5_gram13_left : Option (Grid 12) := box27679_5_gram13_leftRows.map Grid.ofRows
theorem box27679_5_gram13_left_eq : splitChild? row27679Orientation.signs box27679_5_gram13_run0 0 0 1 7 (-141532085585235) false = box27679_5_gram13_left := by decide +kernel

def box27679_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram13_run0 0 0 1 7 (-141532085585235) true).map Grid.toRows)
def box27679_5_gram13_right : Option (Grid 12) := box27679_5_gram13_rightRows.map Grid.ofRows
theorem box27679_5_gram13_right_eq : splitChild? row27679Orientation.signs box27679_5_gram13_run0 0 0 1 7 (-141532085585235) true = box27679_5_gram13_right := by decide +kernel

theorem box27679_5_gram15_run : box27679_5_gram13_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram13_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram13_right

def box27679_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram13_right 0 0 3 4 (165628955677366) false).map Grid.toRows)
def box27679_5_gram15_left : Option (Grid 12) := box27679_5_gram15_leftRows.map Grid.ofRows
theorem box27679_5_gram15_left_eq : splitChild? row27679Orientation.signs box27679_5_gram13_right 0 0 3 4 (165628955677366) false = box27679_5_gram15_left := by decide +kernel

def box27679_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram13_right 0 0 3 4 (165628955677366) true).map Grid.toRows)
def box27679_5_gram15_right : Option (Grid 12) := box27679_5_gram15_rightRows.map Grid.ofRows
theorem box27679_5_gram15_right_eq : splitChild? row27679Orientation.signs box27679_5_gram13_right 0 0 3 4 (165628955677366) true = box27679_5_gram15_right := by decide +kernel

def box27679_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram15_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_5_gram16_run0 : Option (Grid 12) := box27679_5_gram16_run0Rows.map Grid.ofRows
theorem box27679_5_gram16_run0_eq : (box27679_5_gram15_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_5_gram16_run0 := by decide +kernel

theorem box27679_5_gram16_run : box27679_5_gram15_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_5_gram16_run0 :=
  box27679_5_gram16_run0_eq

def box27679_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram16_run0 0 0 1 7 (-121107330360644) false).map Grid.toRows)
def box27679_5_gram16_left : Option (Grid 12) := box27679_5_gram16_leftRows.map Grid.ofRows
theorem box27679_5_gram16_left_eq : splitChild? row27679Orientation.signs box27679_5_gram16_run0 0 0 1 7 (-121107330360644) false = box27679_5_gram16_left := by decide +kernel

def box27679_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram16_run0 0 0 1 7 (-121107330360644) true).map Grid.toRows)
def box27679_5_gram16_right : Option (Grid 12) := box27679_5_gram16_rightRows.map Grid.ofRows
theorem box27679_5_gram16_right_eq : splitChild? row27679Orientation.signs box27679_5_gram16_run0 0 0 1 7 (-121107330360644) true = box27679_5_gram16_right := by decide +kernel

theorem box27679_5_gram56_run : box27679_5_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram0_right

def box27679_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram0_right 0 0 3 4 (125253412774622) false).map Grid.toRows)
def box27679_5_gram56_left : Option (Grid 12) := box27679_5_gram56_leftRows.map Grid.ofRows
theorem box27679_5_gram56_left_eq : splitChild? row27679Orientation.signs box27679_5_gram0_right 0 0 3 4 (125253412774622) false = box27679_5_gram56_left := by decide +kernel

def box27679_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram0_right 0 0 3 4 (125253412774622) true).map Grid.toRows)
def box27679_5_gram56_right : Option (Grid 12) := box27679_5_gram56_rightRows.map Grid.ofRows
theorem box27679_5_gram56_right_eq : splitChild? row27679Orientation.signs box27679_5_gram0_right 0 0 3 4 (125253412774622) true = box27679_5_gram56_right := by decide +kernel

def box27679_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram56_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_5_gram78_run0 : Option (Grid 12) := box27679_5_gram78_run0Rows.map Grid.ofRows
theorem box27679_5_gram78_run0_eq : (box27679_5_gram56_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_5_gram78_run0 := by decide +kernel

theorem box27679_5_gram78_run : box27679_5_gram56_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_5_gram78_run0 :=
  box27679_5_gram78_run0_eq

def box27679_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram78_run0 0 0 1 7 (-59833064686869) false).map Grid.toRows)
def box27679_5_gram78_left : Option (Grid 12) := box27679_5_gram78_leftRows.map Grid.ofRows
theorem box27679_5_gram78_left_eq : splitChild? row27679Orientation.signs box27679_5_gram78_run0 0 0 1 7 (-59833064686869) false = box27679_5_gram78_left := by decide +kernel

def box27679_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram78_run0 0 0 1 7 (-59833064686869) true).map Grid.toRows)
def box27679_5_gram78_right : Option (Grid 12) := box27679_5_gram78_rightRows.map Grid.ofRows
theorem box27679_5_gram78_right_eq : splitChild? row27679Orientation.signs box27679_5_gram78_run0 0 0 1 7 (-59833064686869) true = box27679_5_gram78_right := by decide +kernel

theorem box27679_5_gram79_run : box27679_5_gram78_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram78_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram78_left

def box27679_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram78_left 0 0 3 4 (165628955677366) false).map Grid.toRows)
def box27679_5_gram79_left : Option (Grid 12) := box27679_5_gram79_leftRows.map Grid.ofRows
theorem box27679_5_gram79_left_eq : splitChild? row27679Orientation.signs box27679_5_gram78_left 0 0 3 4 (165628955677366) false = box27679_5_gram79_left := by decide +kernel

def box27679_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram78_left 0 0 3 4 (165628955677366) true).map Grid.toRows)
def box27679_5_gram79_right : Option (Grid 12) := box27679_5_gram79_rightRows.map Grid.ofRows
theorem box27679_5_gram79_right_eq : splitChild? row27679Orientation.signs box27679_5_gram78_left 0 0 3 4 (165628955677366) true = box27679_5_gram79_right := by decide +kernel

def box27679_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram79_left.bind (run row27679Orientation.signs 1 0xb184))).map Grid.toRows)
def box27679_5_gram80_run0 : Option (Grid 12) := box27679_5_gram80_run0Rows.map Grid.ofRows
theorem box27679_5_gram80_run0_eq : (box27679_5_gram79_left.bind (run row27679Orientation.signs 1 0xb184)) = box27679_5_gram80_run0 := by decide +kernel

theorem box27679_5_gram80_run : box27679_5_gram79_left.bind (run row27679Orientation.signs 1 0xb184) = box27679_5_gram80_run0 :=
  box27679_5_gram80_run0_eq

def box27679_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram80_run0 0 0 1 7 (-80257819911461) false).map Grid.toRows)
def box27679_5_gram80_left : Option (Grid 12) := box27679_5_gram80_leftRows.map Grid.ofRows
theorem box27679_5_gram80_left_eq : splitChild? row27679Orientation.signs box27679_5_gram80_run0 0 0 1 7 (-80257819911461) false = box27679_5_gram80_left := by decide +kernel

def box27679_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram80_run0 0 0 1 7 (-80257819911461) true).map Grid.toRows)
def box27679_5_gram80_right : Option (Grid 12) := box27679_5_gram80_rightRows.map Grid.ofRows
theorem box27679_5_gram80_right_eq : splitChild? row27679Orientation.signs box27679_5_gram80_run0 0 0 1 7 (-80257819911461) true = box27679_5_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
