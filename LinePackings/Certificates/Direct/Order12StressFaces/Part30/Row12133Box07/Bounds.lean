module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box12133_7_start : Option (Grid 12) := box12133_7_startRows.map Grid.ofRows
theorem box12133_7_start_eq : (some (angleStart row12133Pattern row12133Cuts (206373934487043, 206743370393976))) = box12133_7_start := by decide +kernel

def box12133_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_start.bind (run row12133Orientation.signs 12 0x61203210213032102130321021303210213084b9b083b173))).map Grid.toRows)
def box12133_7_gram0_run0 : Option (Grid 12) := box12133_7_gram0_run0Rows.map Grid.ofRows
theorem box12133_7_gram0_run0_eq : (box12133_7_start.bind (run row12133Orientation.signs 12 0x61203210213032102130321021303210213084b9b083b173)) = box12133_7_gram0_run0 := by decide +kernel

theorem box12133_7_gram0_run : box12133_7_start.bind (run row12133Orientation.signs 12 0x61203210213032102130321021303210213084b9b083b173) = box12133_7_gram0_run0 :=
  box12133_7_gram0_run0_eq

def box12133_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram0_run0 0 0 1 10 (113944985933378) false).map Grid.toRows)
def box12133_7_gram0_left : Option (Grid 12) := box12133_7_gram0_leftRows.map Grid.ofRows
theorem box12133_7_gram0_left_eq : splitChild? row12133Orientation.signs box12133_7_gram0_run0 0 0 1 10 (113944985933378) false = box12133_7_gram0_left := by decide +kernel

def box12133_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram0_run0 0 0 1 10 (113944985933378) true).map Grid.toRows)
def box12133_7_gram0_right : Option (Grid 12) := box12133_7_gram0_rightRows.map Grid.ofRows
theorem box12133_7_gram0_right_eq : splitChild? row12133Orientation.signs box12133_7_gram0_run0 0 0 1 10 (113944985933378) true = box12133_7_gram0_right := by decide +kernel

theorem box12133_7_gram1_run : box12133_7_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram0_left

def box12133_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram0_left 0 0 1 8 (116139792878994) false).map Grid.toRows)
def box12133_7_gram1_left : Option (Grid 12) := box12133_7_gram1_leftRows.map Grid.ofRows
theorem box12133_7_gram1_left_eq : splitChild? row12133Orientation.signs box12133_7_gram0_left 0 0 1 8 (116139792878994) false = box12133_7_gram1_left := by decide +kernel

def box12133_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram0_left 0 0 1 8 (116139792878994) true).map Grid.toRows)
def box12133_7_gram1_right : Option (Grid 12) := box12133_7_gram1_rightRows.map Grid.ofRows
theorem box12133_7_gram1_right_eq : splitChild? row12133Orientation.signs box12133_7_gram0_left 0 0 1 8 (116139792878994) true = box12133_7_gram1_right := by decide +kernel

theorem box12133_7_gram2_run : box12133_7_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram1_left

def box12133_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram1_left 0 0 4 8 (98352620757526) false).map Grid.toRows)
def box12133_7_gram2_left : Option (Grid 12) := box12133_7_gram2_leftRows.map Grid.ofRows
theorem box12133_7_gram2_left_eq : splitChild? row12133Orientation.signs box12133_7_gram1_left 0 0 4 8 (98352620757526) false = box12133_7_gram2_left := by decide +kernel

def box12133_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram1_left 0 0 4 8 (98352620757526) true).map Grid.toRows)
def box12133_7_gram2_right : Option (Grid 12) := box12133_7_gram2_rightRows.map Grid.ofRows
theorem box12133_7_gram2_right_eq : splitChild? row12133Orientation.signs box12133_7_gram1_left 0 0 4 8 (98352620757526) true = box12133_7_gram2_right := by decide +kernel

def box12133_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_7_gram3_run0 : Option (Grid 12) := box12133_7_gram3_run0Rows.map Grid.ofRows
theorem box12133_7_gram3_run0_eq : (box12133_7_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_7_gram3_run0 := by decide +kernel

theorem box12133_7_gram3_run : box12133_7_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_7_gram3_run0 :=
  box12133_7_gram3_run0_eq

def box12133_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram3_run0 0 0 1 10 (67545793703079) false).map Grid.toRows)
def box12133_7_gram3_left : Option (Grid 12) := box12133_7_gram3_leftRows.map Grid.ofRows
theorem box12133_7_gram3_left_eq : splitChild? row12133Orientation.signs box12133_7_gram3_run0 0 0 1 10 (67545793703079) false = box12133_7_gram3_left := by decide +kernel

def box12133_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram3_run0 0 0 1 10 (67545793703079) true).map Grid.toRows)
def box12133_7_gram3_right : Option (Grid 12) := box12133_7_gram3_rightRows.map Grid.ofRows
theorem box12133_7_gram3_right_eq : splitChild? row12133Orientation.signs box12133_7_gram3_run0 0 0 1 10 (67545793703079) true = box12133_7_gram3_right := by decide +kernel

theorem box12133_7_gram29_run : box12133_7_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram3_right

def box12133_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram3_right 0 0 1 8 (70838004121503) false).map Grid.toRows)
def box12133_7_gram29_left : Option (Grid 12) := box12133_7_gram29_leftRows.map Grid.ofRows
theorem box12133_7_gram29_left_eq : splitChild? row12133Orientation.signs box12133_7_gram3_right 0 0 1 8 (70838004121503) false = box12133_7_gram29_left := by decide +kernel

def box12133_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram3_right 0 0 1 8 (70838004121503) true).map Grid.toRows)
def box12133_7_gram29_right : Option (Grid 12) := box12133_7_gram29_rightRows.map Grid.ofRows
theorem box12133_7_gram29_right_eq : splitChild? row12133Orientation.signs box12133_7_gram3_right 0 0 1 8 (70838004121503) true = box12133_7_gram29_right := by decide +kernel

theorem box12133_7_gram75_run : box12133_7_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram1_right

def box12133_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram1_right 0 0 4 8 (98352620757526) false).map Grid.toRows)
def box12133_7_gram75_left : Option (Grid 12) := box12133_7_gram75_leftRows.map Grid.ofRows
theorem box12133_7_gram75_left_eq : splitChild? row12133Orientation.signs box12133_7_gram1_right 0 0 4 8 (98352620757526) false = box12133_7_gram75_left := by decide +kernel

def box12133_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram1_right 0 0 4 8 (98352620757526) true).map Grid.toRows)
def box12133_7_gram75_right : Option (Grid 12) := box12133_7_gram75_rightRows.map Grid.ofRows
theorem box12133_7_gram75_right_eq : splitChild? row12133Orientation.signs box12133_7_gram1_right 0 0 4 8 (98352620757526) true = box12133_7_gram75_right := by decide +kernel

theorem box12133_7_gram76_run : box12133_7_gram75_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram75_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram75_left

def box12133_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram75_left 0 0 1 10 (67545793703079) false).map Grid.toRows)
def box12133_7_gram76_left : Option (Grid 12) := box12133_7_gram76_leftRows.map Grid.ofRows
theorem box12133_7_gram76_left_eq : splitChild? row12133Orientation.signs box12133_7_gram75_left 0 0 1 10 (67545793703079) false = box12133_7_gram76_left := by decide +kernel

def box12133_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram75_left 0 0 1 10 (67545793703079) true).map Grid.toRows)
def box12133_7_gram76_right : Option (Grid 12) := box12133_7_gram76_rightRows.map Grid.ofRows
theorem box12133_7_gram76_right_eq : splitChild? row12133Orientation.signs box12133_7_gram75_left 0 0 1 10 (67545793703079) true = box12133_7_gram76_right := by decide +kernel

theorem box12133_7_gram77_run : box12133_7_gram76_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram76_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram76_left

def box12133_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram76_left 0 0 1 8 (161441581636485) false).map Grid.toRows)
def box12133_7_gram77_left : Option (Grid 12) := box12133_7_gram77_leftRows.map Grid.ofRows
theorem box12133_7_gram77_left_eq : splitChild? row12133Orientation.signs box12133_7_gram76_left 0 0 1 8 (161441581636485) false = box12133_7_gram77_left := by decide +kernel

def box12133_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram76_left 0 0 1 8 (161441581636485) true).map Grid.toRows)
def box12133_7_gram77_right : Option (Grid 12) := box12133_7_gram77_rightRows.map Grid.ofRows
theorem box12133_7_gram77_right_eq : splitChild? row12133Orientation.signs box12133_7_gram76_left 0 0 1 8 (161441581636485) true = box12133_7_gram77_right := by decide +kernel

theorem box12133_7_gram78_run : box12133_7_gram77_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram77_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram77_left

def box12133_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram77_left 0 0 4 8 (59749611115153) false).map Grid.toRows)
def box12133_7_gram78_left : Option (Grid 12) := box12133_7_gram78_leftRows.map Grid.ofRows
theorem box12133_7_gram78_left_eq : splitChild? row12133Orientation.signs box12133_7_gram77_left 0 0 4 8 (59749611115153) false = box12133_7_gram78_left := by decide +kernel

def box12133_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram77_left 0 0 4 8 (59749611115153) true).map Grid.toRows)
def box12133_7_gram78_right : Option (Grid 12) := box12133_7_gram78_rightRows.map Grid.ofRows
theorem box12133_7_gram78_right_eq : splitChild? row12133Orientation.signs box12133_7_gram77_left 0 0 4 8 (59749611115153) true = box12133_7_gram78_right := by decide +kernel

def box12133_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_7_gram204_run0 : Option (Grid 12) := box12133_7_gram204_run0Rows.map Grid.ofRows
theorem box12133_7_gram204_run0_eq : (box12133_7_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_7_gram204_run0 := by decide +kernel

theorem box12133_7_gram204_run : box12133_7_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_7_gram204_run0 :=
  box12133_7_gram204_run0_eq

def box12133_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_run0 0 0 1 8 (116139792878994) false).map Grid.toRows)
def box12133_7_gram204_left : Option (Grid 12) := box12133_7_gram204_leftRows.map Grid.ofRows
theorem box12133_7_gram204_left_eq : splitChild? row12133Orientation.signs box12133_7_gram204_run0 0 0 1 8 (116139792878994) false = box12133_7_gram204_left := by decide +kernel

def box12133_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram204_run0 0 0 1 8 (116139792878994) true).map Grid.toRows)
def box12133_7_gram204_right : Option (Grid 12) := box12133_7_gram204_rightRows.map Grid.ofRows
theorem box12133_7_gram204_right_eq : splitChild? row12133Orientation.signs box12133_7_gram204_run0 0 0 1 8 (116139792878994) true = box12133_7_gram204_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
