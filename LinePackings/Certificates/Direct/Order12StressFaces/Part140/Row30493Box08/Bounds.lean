module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box30493_8_start : Option (Grid 12) := box30493_8_startRows.map Grid.ofRows
theorem box30493_8_start_eq : (some (angleStart row30493Pattern row30493Cuts (206743370393976, 207112806300908))) = box30493_8_start := by decide +kernel

def box30493_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_8_gram0_run0 : Option (Grid 12) := box30493_8_gram0_run0Rows.map Grid.ofRows
theorem box30493_8_gram0_run0_eq : (box30493_8_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_8_gram0_run0 := by decide +kernel

theorem box30493_8_gram0_run : box30493_8_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_8_gram0_run0 :=
  box30493_8_gram0_run0_eq

def box30493_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram0_run0 0 0 2 3 (114671920349500) false).map Grid.toRows)
def box30493_8_gram0_left : Option (Grid 12) := box30493_8_gram0_leftRows.map Grid.ofRows
theorem box30493_8_gram0_left_eq : splitChild? row30493Orientation.signs box30493_8_gram0_run0 0 0 2 3 (114671920349500) false = box30493_8_gram0_left := by decide +kernel

def box30493_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram0_run0 0 0 2 3 (114671920349500) true).map Grid.toRows)
def box30493_8_gram0_right : Option (Grid 12) := box30493_8_gram0_rightRows.map Grid.ofRows
theorem box30493_8_gram0_right_eq : splitChild? row30493Orientation.signs box30493_8_gram0_run0 0 0 2 3 (114671920349500) true = box30493_8_gram0_right := by decide +kernel

theorem box30493_8_gram1_run : box30493_8_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram0_left

def box30493_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram0_left 0 0 3 5 (-114671920349500) false).map Grid.toRows)
def box30493_8_gram1_left : Option (Grid 12) := box30493_8_gram1_leftRows.map Grid.ofRows
theorem box30493_8_gram1_left_eq : splitChild? row30493Orientation.signs box30493_8_gram0_left 0 0 3 5 (-114671920349500) false = box30493_8_gram1_left := by decide +kernel

def box30493_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram0_left 0 0 3 5 (-114671920349500) true).map Grid.toRows)
def box30493_8_gram1_right : Option (Grid 12) := box30493_8_gram1_rightRows.map Grid.ofRows
theorem box30493_8_gram1_right_eq : splitChild? row30493Orientation.signs box30493_8_gram0_left 0 0 3 5 (-114671920349500) true = box30493_8_gram1_right := by decide +kernel

theorem box30493_8_gram15_run : box30493_8_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram1_right

def box30493_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram1_right 0 0 2 3 (68451477373796) false).map Grid.toRows)
def box30493_8_gram15_left : Option (Grid 12) := box30493_8_gram15_leftRows.map Grid.ofRows
theorem box30493_8_gram15_left_eq : splitChild? row30493Orientation.signs box30493_8_gram1_right 0 0 2 3 (68451477373796) false = box30493_8_gram15_left := by decide +kernel

def box30493_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram1_right 0 0 2 3 (68451477373796) true).map Grid.toRows)
def box30493_8_gram15_right : Option (Grid 12) := box30493_8_gram15_rightRows.map Grid.ofRows
theorem box30493_8_gram15_right_eq : splitChild? row30493Orientation.signs box30493_8_gram1_right 0 0 2 3 (68451477373796) true = box30493_8_gram15_right := by decide +kernel

theorem box30493_8_gram25_run : box30493_8_gram15_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram15_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram15_right

def box30493_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram15_right 0 0 3 5 (-68451477373796) false).map Grid.toRows)
def box30493_8_gram25_left : Option (Grid 12) := box30493_8_gram25_leftRows.map Grid.ofRows
theorem box30493_8_gram25_left_eq : splitChild? row30493Orientation.signs box30493_8_gram15_right 0 0 3 5 (-68451477373796) false = box30493_8_gram25_left := by decide +kernel

def box30493_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram15_right 0 0 3 5 (-68451477373796) true).map Grid.toRows)
def box30493_8_gram25_right : Option (Grid 12) := box30493_8_gram25_rightRows.map Grid.ofRows
theorem box30493_8_gram25_right_eq : splitChild? row30493Orientation.signs box30493_8_gram15_right 0 0 3 5 (-68451477373796) true = box30493_8_gram25_right := by decide +kernel

def box30493_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram25_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_8_gram26_run0 : Option (Grid 12) := box30493_8_gram26_run0Rows.map Grid.ofRows
theorem box30493_8_gram26_run0_eq : (box30493_8_gram25_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_8_gram26_run0 := by decide +kernel

theorem box30493_8_gram26_run : box30493_8_gram25_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_8_gram26_run0 :=
  box30493_8_gram26_run0_eq

def box30493_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram26_run0 0 0 2 3 (91561698861648) false).map Grid.toRows)
def box30493_8_gram26_left : Option (Grid 12) := box30493_8_gram26_leftRows.map Grid.ofRows
theorem box30493_8_gram26_left_eq : splitChild? row30493Orientation.signs box30493_8_gram26_run0 0 0 2 3 (91561698861648) false = box30493_8_gram26_left := by decide +kernel

def box30493_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram26_run0 0 0 2 3 (91561698861648) true).map Grid.toRows)
def box30493_8_gram26_right : Option (Grid 12) := box30493_8_gram26_rightRows.map Grid.ofRows
theorem box30493_8_gram26_right_eq : splitChild? row30493Orientation.signs box30493_8_gram26_run0 0 0 2 3 (91561698861648) true = box30493_8_gram26_right := by decide +kernel

def box30493_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram26_left.bind (run row30493Orientation.signs 4 0xb361b17571207032))).map Grid.toRows)
def box30493_8_gram27_run0 : Option (Grid 12) := box30493_8_gram27_run0Rows.map Grid.ofRows
theorem box30493_8_gram27_run0_eq : (box30493_8_gram26_left.bind (run row30493Orientation.signs 4 0xb361b17571207032)) = box30493_8_gram27_run0 := by decide +kernel

theorem box30493_8_gram27_run : box30493_8_gram26_left.bind (run row30493Orientation.signs 4 0xb361b17571207032) = box30493_8_gram27_run0 :=
  box30493_8_gram27_run0_eq

def box30493_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
def box30493_8_gram27_left : Option (Grid 12) := box30493_8_gram27_leftRows.map Grid.ofRows
theorem box30493_8_gram27_left_eq : splitChild? row30493Orientation.signs box30493_8_gram27_run0 0 0 3 5 (-91561698861648) false = box30493_8_gram27_left := by decide +kernel

def box30493_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
def box30493_8_gram27_right : Option (Grid 12) := box30493_8_gram27_rightRows.map Grid.ofRows
theorem box30493_8_gram27_right_eq : splitChild? row30493Orientation.signs box30493_8_gram27_run0 0 0 3 5 (-91561698861648) true = box30493_8_gram27_right := by decide +kernel

def box30493_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram26_right.bind (run row30493Orientation.signs 5 0x3120215398329532b361))).map Grid.toRows)
def box30493_8_gram80_run0 : Option (Grid 12) := box30493_8_gram80_run0Rows.map Grid.ofRows
theorem box30493_8_gram80_run0_eq : (box30493_8_gram26_right.bind (run row30493Orientation.signs 5 0x3120215398329532b361)) = box30493_8_gram80_run0 := by decide +kernel

theorem box30493_8_gram80_run : box30493_8_gram26_right.bind (run row30493Orientation.signs 5 0x3120215398329532b361) = box30493_8_gram80_run0 :=
  box30493_8_gram80_run0_eq

def box30493_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram80_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
def box30493_8_gram80_left : Option (Grid 12) := box30493_8_gram80_leftRows.map Grid.ofRows
theorem box30493_8_gram80_left_eq : splitChild? row30493Orientation.signs box30493_8_gram80_run0 0 0 3 5 (-91561698861648) false = box30493_8_gram80_left := by decide +kernel

def box30493_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram80_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
def box30493_8_gram80_right : Option (Grid 12) := box30493_8_gram80_rightRows.map Grid.ofRows
theorem box30493_8_gram80_right_eq : splitChild? row30493Orientation.signs box30493_8_gram80_run0 0 0 3 5 (-91561698861648) true = box30493_8_gram80_right := by decide +kernel

theorem box30493_8_gram109_run : box30493_8_gram25_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram25_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram25_right

def box30493_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram25_right 0 0 2 3 (91561698861648) false).map Grid.toRows)
def box30493_8_gram109_left : Option (Grid 12) := box30493_8_gram109_leftRows.map Grid.ofRows
theorem box30493_8_gram109_left_eq : splitChild? row30493Orientation.signs box30493_8_gram25_right 0 0 2 3 (91561698861648) false = box30493_8_gram109_left := by decide +kernel

def box30493_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram25_right 0 0 2 3 (91561698861648) true).map Grid.toRows)
def box30493_8_gram109_right : Option (Grid 12) := box30493_8_gram109_rightRows.map Grid.ofRows
theorem box30493_8_gram109_right_eq : splitChild? row30493Orientation.signs box30493_8_gram25_right 0 0 2 3 (91561698861648) true = box30493_8_gram109_right := by decide +kernel

def box30493_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram109_left.bind (run row30493Orientation.signs 2 0x90727032))).map Grid.toRows)
def box30493_8_gram110_run0 : Option (Grid 12) := box30493_8_gram110_run0Rows.map Grid.ofRows
theorem box30493_8_gram110_run0_eq : (box30493_8_gram109_left.bind (run row30493Orientation.signs 2 0x90727032)) = box30493_8_gram110_run0 := by decide +kernel

theorem box30493_8_gram110_run : box30493_8_gram109_left.bind (run row30493Orientation.signs 2 0x90727032) = box30493_8_gram110_run0 :=
  box30493_8_gram110_run0_eq

def box30493_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram110_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
def box30493_8_gram110_left : Option (Grid 12) := box30493_8_gram110_leftRows.map Grid.ofRows
theorem box30493_8_gram110_left_eq : splitChild? row30493Orientation.signs box30493_8_gram110_run0 0 0 3 5 (-45341255885944) false = box30493_8_gram110_left := by decide +kernel

def box30493_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram110_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
def box30493_8_gram110_right : Option (Grid 12) := box30493_8_gram110_rightRows.map Grid.ofRows
theorem box30493_8_gram110_right_eq : splitChild? row30493Orientation.signs box30493_8_gram110_run0 0 0 3 5 (-45341255885944) true = box30493_8_gram110_right := by decide +kernel

def box30493_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram109_right.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_8_gram129_run0 : Option (Grid 12) := box30493_8_gram129_run0Rows.map Grid.ofRows
theorem box30493_8_gram129_run0_eq : (box30493_8_gram109_right.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_8_gram129_run0 := by decide +kernel

theorem box30493_8_gram129_run : box30493_8_gram109_right.bind (run row30493Orientation.signs 2 0x50737032) = box30493_8_gram129_run0 :=
  box30493_8_gram129_run0_eq

def box30493_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram129_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
def box30493_8_gram129_left : Option (Grid 12) := box30493_8_gram129_leftRows.map Grid.ofRows
theorem box30493_8_gram129_left_eq : splitChild? row30493Orientation.signs box30493_8_gram129_run0 0 0 3 5 (-45341255885944) false = box30493_8_gram129_left := by decide +kernel

def box30493_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram129_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
def box30493_8_gram129_right : Option (Grid 12) := box30493_8_gram129_rightRows.map Grid.ofRows
theorem box30493_8_gram129_right_eq : splitChild? row30493Orientation.signs box30493_8_gram129_run0 0 0 3 5 (-45341255885944) true = box30493_8_gram129_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
