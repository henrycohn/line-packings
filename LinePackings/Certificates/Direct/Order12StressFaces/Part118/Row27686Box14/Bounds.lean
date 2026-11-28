module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206373934487043, 206558652440509)))).map Grid.toRows)
def box27686_14_start : Option (Grid 12) := box27686_14_startRows.map Grid.ofRows
theorem box27686_14_start_eq : (some (angleStart row27686Pattern row27686Cuts (206373934487043, 206558652440509))) = box27686_14_start := by decide +kernel

def box27686_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_14_gram0_run0 : Option (Grid 12) := box27686_14_gram0_run0Rows.map Grid.ofRows
theorem box27686_14_gram0_run0_eq : (box27686_14_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_14_gram0_run0 := by decide +kernel

theorem box27686_14_gram0_run : box27686_14_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_14_gram0_run0 :=
  box27686_14_gram0_run0_eq

def box27686_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_run0 0 0 3 7 (15105840924266) false).map Grid.toRows)
def box27686_14_gram0_left : Option (Grid 12) := box27686_14_gram0_leftRows.map Grid.ofRows
theorem box27686_14_gram0_left_eq : splitChild? row27686Orientation.signs box27686_14_gram0_run0 0 0 3 7 (15105840924266) false = box27686_14_gram0_left := by decide +kernel

def box27686_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_run0 0 0 3 7 (15105840924266) true).map Grid.toRows)
def box27686_14_gram0_right : Option (Grid 12) := box27686_14_gram0_rightRows.map Grid.ofRows
theorem box27686_14_gram0_right_eq : splitChild? row27686Orientation.signs box27686_14_gram0_run0 0 0 3 7 (15105840924266) true = box27686_14_gram0_right := by decide +kernel

theorem box27686_14_gram1_run : box27686_14_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram0_left

def box27686_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_left 0 0 3 7 (-80620564833855) false).map Grid.toRows)
def box27686_14_gram1_left : Option (Grid 12) := box27686_14_gram1_leftRows.map Grid.ofRows
theorem box27686_14_gram1_left_eq : splitChild? row27686Orientation.signs box27686_14_gram0_left 0 0 3 7 (-80620564833855) false = box27686_14_gram1_left := by decide +kernel

def box27686_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_left 0 0 3 7 (-80620564833855) true).map Grid.toRows)
def box27686_14_gram1_right : Option (Grid 12) := box27686_14_gram1_rightRows.map Grid.ofRows
theorem box27686_14_gram1_right_eq : splitChild? row27686Orientation.signs box27686_14_gram0_left 0 0 3 7 (-80620564833855) true = box27686_14_gram1_right := by decide +kernel

theorem box27686_14_gram23_run : box27686_14_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1_right

def box27686_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1_right 0 0 1 7 (-113852626956645) false).map Grid.toRows)
def box27686_14_gram23_left : Option (Grid 12) := box27686_14_gram23_leftRows.map Grid.ofRows
theorem box27686_14_gram23_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1_right 0 0 1 7 (-113852626956645) false = box27686_14_gram23_left := by decide +kernel

def box27686_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1_right 0 0 1 7 (-113852626956645) true).map Grid.toRows)
def box27686_14_gram23_right : Option (Grid 12) := box27686_14_gram23_rightRows.map Grid.ofRows
theorem box27686_14_gram23_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1_right 0 0 1 7 (-113852626956645) true = box27686_14_gram23_right := by decide +kernel

def box27686_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram23_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_14_gram24_run0 : Option (Grid 12) := box27686_14_gram24_run0Rows.map Grid.ofRows
theorem box27686_14_gram24_run0_eq : (box27686_14_gram23_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_14_gram24_run0 := by decide +kernel

theorem box27686_14_gram24_run : box27686_14_gram23_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_14_gram24_run0 :=
  box27686_14_gram24_run0_eq

def box27686_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_run0 0 0 1 10 (113852626956644) false).map Grid.toRows)
def box27686_14_gram24_left : Option (Grid 12) := box27686_14_gram24_leftRows.map Grid.ofRows
theorem box27686_14_gram24_left_eq : splitChild? row27686Orientation.signs box27686_14_gram24_run0 0 0 1 10 (113852626956644) false = box27686_14_gram24_left := by decide +kernel

def box27686_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_run0 0 0 1 10 (113852626956644) true).map Grid.toRows)
def box27686_14_gram24_right : Option (Grid 12) := box27686_14_gram24_rightRows.map Grid.ofRows
theorem box27686_14_gram24_right_eq : splitChild? row27686Orientation.signs box27686_14_gram24_run0 0 0 1 10 (113852626956644) true = box27686_14_gram24_right := by decide +kernel

theorem box27686_14_gram25_run : box27686_14_gram24_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram24_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram24_left

def box27686_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_left 0 0 3 7 (-32757361954795) false).map Grid.toRows)
def box27686_14_gram25_left : Option (Grid 12) := box27686_14_gram25_leftRows.map Grid.ofRows
theorem box27686_14_gram25_left_eq : splitChild? row27686Orientation.signs box27686_14_gram24_left 0 0 3 7 (-32757361954795) false = box27686_14_gram25_left := by decide +kernel

def box27686_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_left 0 0 3 7 (-32757361954795) true).map Grid.toRows)
def box27686_14_gram25_right : Option (Grid 12) := box27686_14_gram25_rightRows.map Grid.ofRows
theorem box27686_14_gram25_right_eq : splitChild? row27686Orientation.signs box27686_14_gram24_left 0 0 3 7 (-32757361954795) true = box27686_14_gram25_right := by decide +kernel

theorem box27686_14_gram90_run : box27686_14_gram24_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram24_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram24_right

def box27686_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_right 0 0 3 7 (-32757361954795) false).map Grid.toRows)
def box27686_14_gram90_left : Option (Grid 12) := box27686_14_gram90_leftRows.map Grid.ofRows
theorem box27686_14_gram90_left_eq : splitChild? row27686Orientation.signs box27686_14_gram24_right 0 0 3 7 (-32757361954795) false = box27686_14_gram90_left := by decide +kernel

def box27686_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram24_right 0 0 3 7 (-32757361954795) true).map Grid.toRows)
def box27686_14_gram90_right : Option (Grid 12) := box27686_14_gram90_rightRows.map Grid.ofRows
theorem box27686_14_gram90_right_eq : splitChild? row27686Orientation.signs box27686_14_gram24_right 0 0 3 7 (-32757361954795) true = box27686_14_gram90_right := by decide +kernel

theorem box27686_14_gram114_run : box27686_14_gram90_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram90_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram90_right

def box27686_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram90_right 0 0 1 10 (160205639698576) false).map Grid.toRows)
def box27686_14_gram114_left : Option (Grid 12) := box27686_14_gram114_leftRows.map Grid.ofRows
theorem box27686_14_gram114_left_eq : splitChild? row27686Orientation.signs box27686_14_gram90_right 0 0 1 10 (160205639698576) false = box27686_14_gram114_left := by decide +kernel

def box27686_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram90_right 0 0 1 10 (160205639698576) true).map Grid.toRows)
def box27686_14_gram114_right : Option (Grid 12) := box27686_14_gram114_rightRows.map Grid.ofRows
theorem box27686_14_gram114_right_eq : splitChild? row27686Orientation.signs box27686_14_gram90_right 0 0 1 10 (160205639698576) true = box27686_14_gram114_right := by decide +kernel

theorem box27686_14_gram115_run : box27686_14_gram114_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram114_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram114_left

def box27686_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram114_left 0 0 1 7 (-160205639698577) false).map Grid.toRows)
def box27686_14_gram115_left : Option (Grid 12) := box27686_14_gram115_leftRows.map Grid.ofRows
theorem box27686_14_gram115_left_eq : splitChild? row27686Orientation.signs box27686_14_gram114_left 0 0 1 7 (-160205639698577) false = box27686_14_gram115_left := by decide +kernel

def box27686_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram114_left 0 0 1 7 (-160205639698577) true).map Grid.toRows)
def box27686_14_gram115_right : Option (Grid 12) := box27686_14_gram115_rightRows.map Grid.ofRows
theorem box27686_14_gram115_right_eq : splitChild? row27686Orientation.signs box27686_14_gram114_left 0 0 1 7 (-160205639698577) true = box27686_14_gram115_right := by decide +kernel

def box27686_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram115_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_14_gram127_run0 : Option (Grid 12) := box27686_14_gram127_run0Rows.map Grid.ofRows
theorem box27686_14_gram127_run0_eq : (box27686_14_gram115_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_14_gram127_run0 := by decide +kernel

theorem box27686_14_gram127_run : box27686_14_gram115_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_14_gram127_run0 :=
  box27686_14_gram127_run0_eq

def box27686_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram127_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
def box27686_14_gram127_left : Option (Grid 12) := box27686_14_gram127_leftRows.map Grid.ofRows
theorem box27686_14_gram127_left_eq : splitChild? row27686Orientation.signs box27686_14_gram127_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram127_left := by decide +kernel

def box27686_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram127_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
def box27686_14_gram127_right : Option (Grid 12) := box27686_14_gram127_rightRows.map Grid.ofRows
theorem box27686_14_gram127_right_eq : splitChild? row27686Orientation.signs box27686_14_gram127_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram127_right := by decide +kernel

theorem box27686_14_gram205_run : box27686_14_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram23_right

def box27686_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram23_right 0 0 1 10 (113852626956644) false).map Grid.toRows)
def box27686_14_gram205_left : Option (Grid 12) := box27686_14_gram205_leftRows.map Grid.ofRows
theorem box27686_14_gram205_left_eq : splitChild? row27686Orientation.signs box27686_14_gram23_right 0 0 1 10 (113852626956644) false = box27686_14_gram205_left := by decide +kernel

def box27686_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram23_right 0 0 1 10 (113852626956644) true).map Grid.toRows)
def box27686_14_gram205_right : Option (Grid 12) := box27686_14_gram205_rightRows.map Grid.ofRows
theorem box27686_14_gram205_right_eq : splitChild? row27686Orientation.signs box27686_14_gram23_right 0 0 1 10 (113852626956644) true = box27686_14_gram205_right := by decide +kernel

theorem box27686_14_gram206_run : box27686_14_gram205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram205_left

def box27686_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram205_left 0 0 3 7 (-32757361954795) false).map Grid.toRows)
def box27686_14_gram206_left : Option (Grid 12) := box27686_14_gram206_leftRows.map Grid.ofRows
theorem box27686_14_gram206_left_eq : splitChild? row27686Orientation.signs box27686_14_gram205_left 0 0 3 7 (-32757361954795) false = box27686_14_gram206_left := by decide +kernel

def box27686_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram205_left 0 0 3 7 (-32757361954795) true).map Grid.toRows)
def box27686_14_gram206_right : Option (Grid 12) := box27686_14_gram206_rightRows.map Grid.ofRows
theorem box27686_14_gram206_right_eq : splitChild? row27686Orientation.signs box27686_14_gram205_left 0 0 3 7 (-32757361954795) true = box27686_14_gram206_right := by decide +kernel

def box27686_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram206_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_14_gram230_run0 : Option (Grid 12) := box27686_14_gram230_run0Rows.map Grid.ofRows
theorem box27686_14_gram230_run0_eq : (box27686_14_gram206_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_14_gram230_run0 := by decide +kernel

theorem box27686_14_gram230_run : box27686_14_gram206_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_14_gram230_run0 :=
  box27686_14_gram230_run0_eq

def box27686_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram230_run0 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram230_left : Option (Grid 12) := box27686_14_gram230_leftRows.map Grid.ofRows
theorem box27686_14_gram230_left_eq : splitChild? row27686Orientation.signs box27686_14_gram230_run0 0 0 1 7 (-67499614214713) false = box27686_14_gram230_left := by decide +kernel

def box27686_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram230_run0 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram230_right : Option (Grid 12) := box27686_14_gram230_rightRows.map Grid.ofRows
theorem box27686_14_gram230_right_eq : splitChild? row27686Orientation.signs box27686_14_gram230_run0 0 0 1 7 (-67499614214713) true = box27686_14_gram230_right := by decide +kernel

def box27686_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram230_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332707031))).map Grid.toRows)
def box27686_14_gram266_run0 : Option (Grid 12) := box27686_14_gram266_run0Rows.map Grid.ofRows
theorem box27686_14_gram266_run0_eq : (box27686_14_gram230_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332707031)) = box27686_14_gram266_run0 := by decide +kernel

theorem box27686_14_gram266_run : box27686_14_gram230_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332707031) = box27686_14_gram266_run0 :=
  box27686_14_gram266_run0_eq

def box27686_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram266_run0 0 0 1 10 (67499614214712) false).map Grid.toRows)
def box27686_14_gram266_left : Option (Grid 12) := box27686_14_gram266_leftRows.map Grid.ofRows
theorem box27686_14_gram266_left_eq : splitChild? row27686Orientation.signs box27686_14_gram266_run0 0 0 1 10 (67499614214712) false = box27686_14_gram266_left := by decide +kernel

def box27686_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram266_run0 0 0 1 10 (67499614214712) true).map Grid.toRows)
def box27686_14_gram266_right : Option (Grid 12) := box27686_14_gram266_rightRows.map Grid.ofRows
theorem box27686_14_gram266_right_eq : splitChild? row27686Orientation.signs box27686_14_gram266_run0 0 0 1 10 (67499614214712) true = box27686_14_gram266_right := by decide +kernel

theorem box27686_14_gram283_run : box27686_14_gram205_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram205_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram205_right

def box27686_14_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram205_right 0 0 3 7 (-32757361954795) false).map Grid.toRows)
def box27686_14_gram283_left : Option (Grid 12) := box27686_14_gram283_leftRows.map Grid.ofRows
theorem box27686_14_gram283_left_eq : splitChild? row27686Orientation.signs box27686_14_gram205_right 0 0 3 7 (-32757361954795) false = box27686_14_gram283_left := by decide +kernel

def box27686_14_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram205_right 0 0 3 7 (-32757361954795) true).map Grid.toRows)
def box27686_14_gram283_right : Option (Grid 12) := box27686_14_gram283_rightRows.map Grid.ofRows
theorem box27686_14_gram283_right_eq : splitChild? row27686Orientation.signs box27686_14_gram205_right 0 0 3 7 (-32757361954795) true = box27686_14_gram283_right := by decide +kernel

def box27686_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram283_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_14_gram297_run0 : Option (Grid 12) := box27686_14_gram297_run0Rows.map Grid.ofRows
theorem box27686_14_gram297_run0_eq : (box27686_14_gram283_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_14_gram297_run0 := by decide +kernel

theorem box27686_14_gram297_run : box27686_14_gram283_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_14_gram297_run0 :=
  box27686_14_gram297_run0_eq

def box27686_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram297_run0 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram297_left : Option (Grid 12) := box27686_14_gram297_leftRows.map Grid.ofRows
theorem box27686_14_gram297_left_eq : splitChild? row27686Orientation.signs box27686_14_gram297_run0 0 0 1 7 (-67499614214713) false = box27686_14_gram297_left := by decide +kernel

def box27686_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram297_run0 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram297_right : Option (Grid 12) := box27686_14_gram297_rightRows.map Grid.ofRows
theorem box27686_14_gram297_right_eq : splitChild? row27686Orientation.signs box27686_14_gram297_run0 0 0 1 7 (-67499614214713) true = box27686_14_gram297_right := by decide +kernel

theorem box27686_14_gram298_run : box27686_14_gram297_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram297_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram297_left

def box27686_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram297_left 0 0 1 10 (160205639698576) false).map Grid.toRows)
def box27686_14_gram298_left : Option (Grid 12) := box27686_14_gram298_leftRows.map Grid.ofRows
theorem box27686_14_gram298_left_eq : splitChild? row27686Orientation.signs box27686_14_gram297_left 0 0 1 10 (160205639698576) false = box27686_14_gram298_left := by decide +kernel

def box27686_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram297_left 0 0 1 10 (160205639698576) true).map Grid.toRows)
def box27686_14_gram298_right : Option (Grid 12) := box27686_14_gram298_rightRows.map Grid.ofRows
theorem box27686_14_gram298_right_eq : splitChild? row27686Orientation.signs box27686_14_gram297_left 0 0 1 10 (160205639698576) true = box27686_14_gram298_right := by decide +kernel

def box27686_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram298_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_14_gram299_run0 : Option (Grid 12) := box27686_14_gram299_run0Rows.map Grid.ofRows
theorem box27686_14_gram299_run0_eq : (box27686_14_gram298_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_14_gram299_run0 := by decide +kernel

theorem box27686_14_gram299_run : box27686_14_gram298_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_14_gram299_run0 :=
  box27686_14_gram299_run0_eq

def box27686_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram299_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
def box27686_14_gram299_left : Option (Grid 12) := box27686_14_gram299_leftRows.map Grid.ofRows
theorem box27686_14_gram299_left_eq : splitChild? row27686Orientation.signs box27686_14_gram299_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram299_left := by decide +kernel

def box27686_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram299_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
def box27686_14_gram299_right : Option (Grid 12) := box27686_14_gram299_rightRows.map Grid.ofRows
theorem box27686_14_gram299_right_eq : splitChild? row27686Orientation.signs box27686_14_gram299_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram299_right := by decide +kernel

def box27686_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_14_gram300_run0 : Option (Grid 12) := box27686_14_gram300_run0Rows.map Grid.ofRows
theorem box27686_14_gram300_run0_eq : (box27686_14_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_14_gram300_run0 := by decide +kernel

theorem box27686_14_gram300_run : box27686_14_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_14_gram300_run0 :=
  box27686_14_gram300_run0_eq

def box27686_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram300_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram300_left : Option (Grid 12) := box27686_14_gram300_leftRows.map Grid.ofRows
theorem box27686_14_gram300_left_eq : splitChild? row27686Orientation.signs box27686_14_gram300_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram300_left := by decide +kernel

def box27686_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram300_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram300_right : Option (Grid 12) := box27686_14_gram300_rightRows.map Grid.ofRows
theorem box27686_14_gram300_right_eq : splitChild? row27686Orientation.signs box27686_14_gram300_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram300_right := by decide +kernel

def box27686_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram300_right.bind (run row27686Orientation.signs 11 0x92302130217384313270a9749574a471437197317031))).map Grid.toRows)
def box27686_14_gram324_run0 : Option (Grid 12) := box27686_14_gram324_run0Rows.map Grid.ofRows
theorem box27686_14_gram324_run0_eq : (box27686_14_gram300_right.bind (run row27686Orientation.signs 11 0x92302130217384313270a9749574a471437197317031)) = box27686_14_gram324_run0 := by decide +kernel

theorem box27686_14_gram324_run : box27686_14_gram300_right.bind (run row27686Orientation.signs 11 0x92302130217384313270a9749574a471437197317031) = box27686_14_gram324_run0 :=
  box27686_14_gram324_run0_eq

def box27686_14_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram324_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram324_left : Option (Grid 12) := box27686_14_gram324_leftRows.map Grid.ofRows
theorem box27686_14_gram324_left_eq : splitChild? row27686Orientation.signs box27686_14_gram324_run0 0 0 1 10 (137029133327610) false = box27686_14_gram324_left := by decide +kernel

def box27686_14_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram324_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram324_right : Option (Grid 12) := box27686_14_gram324_rightRows.map Grid.ofRows
theorem box27686_14_gram324_right_eq : splitChild? row27686Orientation.signs box27686_14_gram324_run0 0 0 1 10 (137029133327610) true = box27686_14_gram324_right := by decide +kernel

theorem box27686_14_gram345_run : box27686_14_gram299_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram299_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram299_right

def box27686_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram299_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram345_left : Option (Grid 12) := box27686_14_gram345_leftRows.map Grid.ofRows
theorem box27686_14_gram345_left_eq : splitChild? row27686Orientation.signs box27686_14_gram299_right 0 0 1 7 (-90676120585679) false = box27686_14_gram345_left := by decide +kernel

def box27686_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram299_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram345_right : Option (Grid 12) := box27686_14_gram345_rightRows.map Grid.ofRows
theorem box27686_14_gram345_right_eq : splitChild? row27686Orientation.signs box27686_14_gram299_right 0 0 1 7 (-90676120585679) true = box27686_14_gram345_right := by decide +kernel

def box27686_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram345_left.bind (run row27686Orientation.signs 10 0x4031923091434371a941954132704375a4715471))).map Grid.toRows)
def box27686_14_gram346_run0 : Option (Grid 12) := box27686_14_gram346_run0Rows.map Grid.ofRows
theorem box27686_14_gram346_run0_eq : (box27686_14_gram345_left.bind (run row27686Orientation.signs 10 0x4031923091434371a941954132704375a4715471)) = box27686_14_gram346_run0 := by decide +kernel

theorem box27686_14_gram346_run : box27686_14_gram345_left.bind (run row27686Orientation.signs 10 0x4031923091434371a941954132704375a4715471) = box27686_14_gram346_run0 :=
  box27686_14_gram346_run0_eq

def box27686_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram346_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram346_left : Option (Grid 12) := box27686_14_gram346_leftRows.map Grid.ofRows
theorem box27686_14_gram346_left_eq : splitChild? row27686Orientation.signs box27686_14_gram346_run0 0 0 1 10 (137029133327610) false = box27686_14_gram346_left := by decide +kernel

def box27686_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram346_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram346_right : Option (Grid 12) := box27686_14_gram346_rightRows.map Grid.ofRows
theorem box27686_14_gram346_right_eq : splitChild? row27686Orientation.signs box27686_14_gram346_run0 0 0 1 10 (137029133327610) true = box27686_14_gram346_right := by decide +kernel

def box27686_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram345_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_14_gram381_run0 : Option (Grid 12) := box27686_14_gram381_run0Rows.map Grid.ofRows
theorem box27686_14_gram381_run0_eq : (box27686_14_gram345_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031)) = box27686_14_gram381_run0 := by decide +kernel

theorem box27686_14_gram381_run : box27686_14_gram345_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031) = box27686_14_gram381_run0 :=
  box27686_14_gram381_run0_eq

def box27686_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram381_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram381_left : Option (Grid 12) := box27686_14_gram381_leftRows.map Grid.ofRows
theorem box27686_14_gram381_left_eq : splitChild? row27686Orientation.signs box27686_14_gram381_run0 0 0 1 10 (137029133327610) false = box27686_14_gram381_left := by decide +kernel

def box27686_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram381_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram381_right : Option (Grid 12) := box27686_14_gram381_rightRows.map Grid.ofRows
theorem box27686_14_gram381_right_eq : splitChild? row27686Orientation.signs box27686_14_gram381_run0 0 0 1 10 (137029133327610) true = box27686_14_gram381_right := by decide +kernel

def box27686_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram381_right.bind (run row27686Orientation.signs 3 0x75a1a371a941))).map Grid.toRows)
def box27686_14_gram397_run0 : Option (Grid 12) := box27686_14_gram397_run0Rows.map Grid.ofRows
theorem box27686_14_gram397_run0_eq : (box27686_14_gram381_right.bind (run row27686Orientation.signs 3 0x75a1a371a941)) = box27686_14_gram397_run0 := by decide +kernel

theorem box27686_14_gram397_run : box27686_14_gram381_right.bind (run row27686Orientation.signs 3 0x75a1a371a941) = box27686_14_gram397_run0 :=
  box27686_14_gram397_run0_eq

def box27686_14_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram397_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
def box27686_14_gram397_left : Option (Grid 12) := box27686_14_gram397_leftRows.map Grid.ofRows
theorem box27686_14_gram397_left_eq : splitChild? row27686Orientation.signs box27686_14_gram397_run0 0 0 3 7 (3140040204500) false = box27686_14_gram397_left := by decide +kernel

def box27686_14_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram397_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
def box27686_14_gram397_right : Option (Grid 12) := box27686_14_gram397_rightRows.map Grid.ofRows
theorem box27686_14_gram397_right_eq : splitChild? row27686Orientation.signs box27686_14_gram397_run0 0 0 3 7 (3140040204500) true = box27686_14_gram397_right := by decide +kernel

def box27686_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram297_right.bind (run row27686Orientation.signs 7 0x21303210217321303270a1737031))).map Grid.toRows)
def box27686_14_gram435_run0 : Option (Grid 12) := box27686_14_gram435_run0Rows.map Grid.ofRows
theorem box27686_14_gram435_run0_eq : (box27686_14_gram297_right.bind (run row27686Orientation.signs 7 0x21303210217321303270a1737031)) = box27686_14_gram435_run0 := by decide +kernel

theorem box27686_14_gram435_run : box27686_14_gram297_right.bind (run row27686Orientation.signs 7 0x21303210217321303270a1737031) = box27686_14_gram435_run0 :=
  box27686_14_gram435_run0_eq

def box27686_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram435_run0 0 0 1 10 (145821568625667) false).map Grid.toRows)
def box27686_14_gram435_left : Option (Grid 12) := box27686_14_gram435_leftRows.map Grid.ofRows
theorem box27686_14_gram435_left_eq : splitChild? row27686Orientation.signs box27686_14_gram435_run0 0 0 1 10 (145821568625667) false = box27686_14_gram435_left := by decide +kernel

def box27686_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram435_run0 0 0 1 10 (145821568625667) true).map Grid.toRows)
def box27686_14_gram435_right : Option (Grid 12) := box27686_14_gram435_rightRows.map Grid.ofRows
theorem box27686_14_gram435_right_eq : splitChild? row27686Orientation.signs box27686_14_gram435_run0 0 0 1 10 (145821568625667) true = box27686_14_gram435_right := by decide +kernel

theorem box27686_14_gram458_run : box27686_14_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram0_right

def box27686_14_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_right 0 0 3 7 (110832246682387) false).map Grid.toRows)
def box27686_14_gram458_left : Option (Grid 12) := box27686_14_gram458_leftRows.map Grid.ofRows
theorem box27686_14_gram458_left_eq : splitChild? row27686Orientation.signs box27686_14_gram0_right 0 0 3 7 (110832246682387) false = box27686_14_gram458_left := by decide +kernel

def box27686_14_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram0_right 0 0 3 7 (110832246682387) true).map Grid.toRows)
def box27686_14_gram458_right : Option (Grid 12) := box27686_14_gram458_rightRows.map Grid.ofRows
theorem box27686_14_gram458_right_eq : splitChild? row27686Orientation.signs box27686_14_gram0_right 0 0 3 7 (110832246682387) true = box27686_14_gram458_right := by decide +kernel

theorem box27686_14_gram459_run : box27686_14_gram458_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram458_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram458_left

def box27686_14_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram458_left 0 0 1 7 (-113852626956645) false).map Grid.toRows)
def box27686_14_gram459_left : Option (Grid 12) := box27686_14_gram459_leftRows.map Grid.ofRows
theorem box27686_14_gram459_left_eq : splitChild? row27686Orientation.signs box27686_14_gram458_left 0 0 1 7 (-113852626956645) false = box27686_14_gram459_left := by decide +kernel

def box27686_14_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram458_left 0 0 1 7 (-113852626956645) true).map Grid.toRows)
def box27686_14_gram459_right : Option (Grid 12) := box27686_14_gram459_rightRows.map Grid.ofRows
theorem box27686_14_gram459_right_eq : splitChild? row27686Orientation.signs box27686_14_gram458_left 0 0 1 7 (-113852626956645) true = box27686_14_gram459_right := by decide +kernel

def box27686_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram459_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_14_gram460_run0 : Option (Grid 12) := box27686_14_gram460_run0Rows.map Grid.ofRows
theorem box27686_14_gram460_run0_eq : (box27686_14_gram459_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_14_gram460_run0 := by decide +kernel

theorem box27686_14_gram460_run : box27686_14_gram459_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_14_gram460_run0 :=
  box27686_14_gram460_run0_eq

def box27686_14_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram460_run0 0 0 1 10 (113852626956644) false).map Grid.toRows)
def box27686_14_gram460_left : Option (Grid 12) := box27686_14_gram460_leftRows.map Grid.ofRows
theorem box27686_14_gram460_left_eq : splitChild? row27686Orientation.signs box27686_14_gram460_run0 0 0 1 10 (113852626956644) false = box27686_14_gram460_left := by decide +kernel

def box27686_14_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram460_run0 0 0 1 10 (113852626956644) true).map Grid.toRows)
def box27686_14_gram460_right : Option (Grid 12) := box27686_14_gram460_rightRows.map Grid.ofRows
theorem box27686_14_gram460_right_eq : splitChild? row27686Orientation.signs box27686_14_gram460_run0 0 0 1 10 (113852626956644) true = box27686_14_gram460_right := by decide +kernel

theorem box27686_14_gram539_run : box27686_14_gram459_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram459_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram459_right

def box27686_14_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram459_right 0 0 1 10 (113852626956644) false).map Grid.toRows)
def box27686_14_gram539_left : Option (Grid 12) := box27686_14_gram539_leftRows.map Grid.ofRows
theorem box27686_14_gram539_left_eq : splitChild? row27686Orientation.signs box27686_14_gram459_right 0 0 1 10 (113852626956644) false = box27686_14_gram539_left := by decide +kernel

def box27686_14_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram459_right 0 0 1 10 (113852626956644) true).map Grid.toRows)
def box27686_14_gram539_right : Option (Grid 12) := box27686_14_gram539_rightRows.map Grid.ofRows
theorem box27686_14_gram539_right_eq : splitChild? row27686Orientation.signs box27686_14_gram459_right 0 0 1 10 (113852626956644) true = box27686_14_gram539_right := by decide +kernel

theorem box27686_14_gram540_run : box27686_14_gram539_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram539_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram539_left

def box27686_14_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram539_left 0 0 3 7 (62969043803326) false).map Grid.toRows)
def box27686_14_gram540_left : Option (Grid 12) := box27686_14_gram540_leftRows.map Grid.ofRows
theorem box27686_14_gram540_left_eq : splitChild? row27686Orientation.signs box27686_14_gram539_left 0 0 3 7 (62969043803326) false = box27686_14_gram540_left := by decide +kernel

def box27686_14_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram539_left 0 0 3 7 (62969043803326) true).map Grid.toRows)
def box27686_14_gram540_right : Option (Grid 12) := box27686_14_gram540_rightRows.map Grid.ofRows
theorem box27686_14_gram540_right_eq : splitChild? row27686Orientation.signs box27686_14_gram539_left 0 0 3 7 (62969043803326) true = box27686_14_gram540_right := by decide +kernel

theorem box27686_14_gram541_run : box27686_14_gram540_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram540_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram540_left

def box27686_14_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram540_left 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram541_left : Option (Grid 12) := box27686_14_gram541_leftRows.map Grid.ofRows
theorem box27686_14_gram541_left_eq : splitChild? row27686Orientation.signs box27686_14_gram540_left 0 0 1 7 (-67499614214713) false = box27686_14_gram541_left := by decide +kernel

def box27686_14_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram540_left 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram541_right : Option (Grid 12) := box27686_14_gram541_rightRows.map Grid.ofRows
theorem box27686_14_gram541_right_eq : splitChild? row27686Orientation.signs box27686_14_gram540_left 0 0 1 7 (-67499614214713) true = box27686_14_gram541_right := by decide +kernel

theorem box27686_14_gram585_run : box27686_14_gram541_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram541_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram541_right

def box27686_14_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram541_right 0 0 1 10 (67499614214712) false).map Grid.toRows)
def box27686_14_gram585_left : Option (Grid 12) := box27686_14_gram585_leftRows.map Grid.ofRows
theorem box27686_14_gram585_left_eq : splitChild? row27686Orientation.signs box27686_14_gram541_right 0 0 1 10 (67499614214712) false = box27686_14_gram585_left := by decide +kernel

def box27686_14_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram541_right 0 0 1 10 (67499614214712) true).map Grid.toRows)
def box27686_14_gram585_right : Option (Grid 12) := box27686_14_gram585_rightRows.map Grid.ofRows
theorem box27686_14_gram585_right_eq : splitChild? row27686Orientation.signs box27686_14_gram541_right 0 0 1 10 (67499614214712) true = box27686_14_gram585_right := by decide +kernel

theorem box27686_14_gram601_run : box27686_14_gram585_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram585_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram585_right

def box27686_14_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram585_right 0 0 3 7 (39037442363796) false).map Grid.toRows)
def box27686_14_gram601_left : Option (Grid 12) := box27686_14_gram601_leftRows.map Grid.ofRows
theorem box27686_14_gram601_left_eq : splitChild? row27686Orientation.signs box27686_14_gram585_right 0 0 3 7 (39037442363796) false = box27686_14_gram601_left := by decide +kernel

def box27686_14_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram585_right 0 0 3 7 (39037442363796) true).map Grid.toRows)
def box27686_14_gram601_right : Option (Grid 12) := box27686_14_gram601_rightRows.map Grid.ofRows
theorem box27686_14_gram601_right_eq : splitChild? row27686Orientation.signs box27686_14_gram585_right 0 0 3 7 (39037442363796) true = box27686_14_gram601_right := by decide +kernel

theorem box27686_14_gram619_run : box27686_14_gram601_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram601_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram601_right

def box27686_14_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram601_right 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram619_left : Option (Grid 12) := box27686_14_gram619_leftRows.map Grid.ofRows
theorem box27686_14_gram619_left_eq : splitChild? row27686Orientation.signs box27686_14_gram601_right 0 0 1 7 (-44323107843747) false = box27686_14_gram619_left := by decide +kernel

def box27686_14_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram601_right 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram619_right : Option (Grid 12) := box27686_14_gram619_rightRows.map Grid.ofRows
theorem box27686_14_gram619_right_eq : splitChild? row27686Orientation.signs box27686_14_gram601_right 0 0 1 7 (-44323107843747) true = box27686_14_gram619_right := by decide +kernel

theorem box27686_14_gram642_run : box27686_14_gram540_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram540_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram540_right

def box27686_14_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram540_right 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram642_left : Option (Grid 12) := box27686_14_gram642_leftRows.map Grid.ofRows
theorem box27686_14_gram642_left_eq : splitChild? row27686Orientation.signs box27686_14_gram540_right 0 0 1 7 (-67499614214713) false = box27686_14_gram642_left := by decide +kernel

def box27686_14_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram540_right 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram642_right : Option (Grid 12) := box27686_14_gram642_rightRows.map Grid.ofRows
theorem box27686_14_gram642_right_eq : splitChild? row27686Orientation.signs box27686_14_gram540_right 0 0 1 7 (-67499614214713) true = box27686_14_gram642_right := by decide +kernel

theorem box27686_14_gram688_run : box27686_14_gram642_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram642_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram642_right

def box27686_14_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram642_right 0 0 1 10 (67499614214712) false).map Grid.toRows)
def box27686_14_gram688_left : Option (Grid 12) := box27686_14_gram688_leftRows.map Grid.ofRows
theorem box27686_14_gram688_left_eq : splitChild? row27686Orientation.signs box27686_14_gram642_right 0 0 1 10 (67499614214712) false = box27686_14_gram688_left := by decide +kernel

def box27686_14_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram642_right 0 0 1 10 (67499614214712) true).map Grid.toRows)
def box27686_14_gram688_right : Option (Grid 12) := box27686_14_gram688_rightRows.map Grid.ofRows
theorem box27686_14_gram688_right_eq : splitChild? row27686Orientation.signs box27686_14_gram642_right 0 0 1 10 (67499614214712) true = box27686_14_gram688_right := by decide +kernel

def box27686_14_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram688_left.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
def box27686_14_gram689_run0 : Option (Grid 12) := box27686_14_gram689_run0Rows.map Grid.ofRows
theorem box27686_14_gram689_run0_eq : (box27686_14_gram688_left.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_14_gram689_run0 := by decide +kernel

theorem box27686_14_gram689_run : box27686_14_gram688_left.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_14_gram689_run0 :=
  box27686_14_gram689_run0_eq

def box27686_14_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram689_run0 0 0 3 7 (86900645242856) false).map Grid.toRows)
def box27686_14_gram689_left : Option (Grid 12) := box27686_14_gram689_leftRows.map Grid.ofRows
theorem box27686_14_gram689_left_eq : splitChild? row27686Orientation.signs box27686_14_gram689_run0 0 0 3 7 (86900645242856) false = box27686_14_gram689_left := by decide +kernel

def box27686_14_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram689_run0 0 0 3 7 (86900645242856) true).map Grid.toRows)
def box27686_14_gram689_right : Option (Grid 12) := box27686_14_gram689_rightRows.map Grid.ofRows
theorem box27686_14_gram689_right_eq : splitChild? row27686Orientation.signs box27686_14_gram689_run0 0 0 3 7 (86900645242856) true = box27686_14_gram689_right := by decide +kernel

theorem box27686_14_gram736_run : box27686_14_gram688_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram688_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram688_right

def box27686_14_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram688_right 0 0 3 7 (86900645242856) false).map Grid.toRows)
def box27686_14_gram736_left : Option (Grid 12) := box27686_14_gram736_leftRows.map Grid.ofRows
theorem box27686_14_gram736_left_eq : splitChild? row27686Orientation.signs box27686_14_gram688_right 0 0 3 7 (86900645242856) false = box27686_14_gram736_left := by decide +kernel

def box27686_14_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram688_right 0 0 3 7 (86900645242856) true).map Grid.toRows)
def box27686_14_gram736_right : Option (Grid 12) := box27686_14_gram736_rightRows.map Grid.ofRows
theorem box27686_14_gram736_right_eq : splitChild? row27686Orientation.signs box27686_14_gram688_right 0 0 3 7 (86900645242856) true = box27686_14_gram736_right := by decide +kernel

theorem box27686_14_gram737_run : box27686_14_gram736_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram736_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram736_left

def box27686_14_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram736_left 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram737_left : Option (Grid 12) := box27686_14_gram737_leftRows.map Grid.ofRows
theorem box27686_14_gram737_left_eq : splitChild? row27686Orientation.signs box27686_14_gram736_left 0 0 1 7 (-44323107843747) false = box27686_14_gram737_left := by decide +kernel

def box27686_14_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram736_left 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram737_right : Option (Grid 12) := box27686_14_gram737_rightRows.map Grid.ofRows
theorem box27686_14_gram737_right_eq : splitChild? row27686Orientation.signs box27686_14_gram736_left 0 0 1 7 (-44323107843747) true = box27686_14_gram737_right := by decide +kernel

def box27686_14_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram737_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_14_gram745_run0 : Option (Grid 12) := box27686_14_gram745_run0Rows.map Grid.ofRows
theorem box27686_14_gram745_run0_eq : (box27686_14_gram737_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram745_run0 := by decide +kernel

theorem box27686_14_gram745_run : box27686_14_gram737_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram745_run0 :=
  box27686_14_gram745_run0_eq

def box27686_14_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram745_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
def box27686_14_gram745_left : Option (Grid 12) := box27686_14_gram745_leftRows.map Grid.ofRows
theorem box27686_14_gram745_left_eq : splitChild? row27686Orientation.signs box27686_14_gram745_run0 0 0 1 10 (90676120585678) false = box27686_14_gram745_left := by decide +kernel

def box27686_14_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram745_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
def box27686_14_gram745_right : Option (Grid 12) := box27686_14_gram745_rightRows.map Grid.ofRows
theorem box27686_14_gram745_right_eq : splitChild? row27686Orientation.signs box27686_14_gram745_run0 0 0 1 10 (90676120585678) true = box27686_14_gram745_right := by decide +kernel

theorem box27686_14_gram778_run : box27686_14_gram736_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram736_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram736_right

def box27686_14_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram736_right 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram778_left : Option (Grid 12) := box27686_14_gram778_leftRows.map Grid.ofRows
theorem box27686_14_gram778_left_eq : splitChild? row27686Orientation.signs box27686_14_gram736_right 0 0 1 7 (-44323107843747) false = box27686_14_gram778_left := by decide +kernel

def box27686_14_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram736_right 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram778_right : Option (Grid 12) := box27686_14_gram778_rightRows.map Grid.ofRows
theorem box27686_14_gram778_right_eq : splitChild? row27686Orientation.signs box27686_14_gram736_right 0 0 1 7 (-44323107843747) true = box27686_14_gram778_right := by decide +kernel

theorem box27686_14_gram786_run : box27686_14_gram778_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram778_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram778_right

def box27686_14_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram778_right 0 0 1 10 (90676120585678) false).map Grid.toRows)
def box27686_14_gram786_left : Option (Grid 12) := box27686_14_gram786_leftRows.map Grid.ofRows
theorem box27686_14_gram786_left_eq : splitChild? row27686Orientation.signs box27686_14_gram778_right 0 0 1 10 (90676120585678) false = box27686_14_gram786_left := by decide +kernel

def box27686_14_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram778_right 0 0 1 10 (90676120585678) true).map Grid.toRows)
def box27686_14_gram786_right : Option (Grid 12) := box27686_14_gram786_rightRows.map Grid.ofRows
theorem box27686_14_gram786_right_eq : splitChild? row27686Orientation.signs box27686_14_gram778_right 0 0 1 10 (90676120585678) true = box27686_14_gram786_right := by decide +kernel

def box27686_14_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram786_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_14_gram787_run0 : Option (Grid 12) := box27686_14_gram787_run0Rows.map Grid.ofRows
theorem box27686_14_gram787_run0_eq : (box27686_14_gram786_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_14_gram787_run0 := by decide +kernel

theorem box27686_14_gram787_run : box27686_14_gram786_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_14_gram787_run0 :=
  box27686_14_gram787_run0_eq

def box27686_14_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram787_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
def box27686_14_gram787_left : Option (Grid 12) := box27686_14_gram787_leftRows.map Grid.ofRows
theorem box27686_14_gram787_left_eq : splitChild? row27686Orientation.signs box27686_14_gram787_run0 0 0 3 7 (98866445962621) false = box27686_14_gram787_left := by decide +kernel

def box27686_14_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram787_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
def box27686_14_gram787_right : Option (Grid 12) := box27686_14_gram787_rightRows.map Grid.ofRows
theorem box27686_14_gram787_right_eq : splitChild? row27686Orientation.signs box27686_14_gram787_run0 0 0 3 7 (98866445962621) true = box27686_14_gram787_right := by decide +kernel

theorem box27686_14_gram812_run : box27686_14_gram786_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram786_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram786_right

def box27686_14_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram786_right 0 0 3 7 (98866445962621) false).map Grid.toRows)
def box27686_14_gram812_left : Option (Grid 12) := box27686_14_gram812_leftRows.map Grid.ofRows
theorem box27686_14_gram812_left_eq : splitChild? row27686Orientation.signs box27686_14_gram786_right 0 0 3 7 (98866445962621) false = box27686_14_gram812_left := by decide +kernel

def box27686_14_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram786_right 0 0 3 7 (98866445962621) true).map Grid.toRows)
def box27686_14_gram812_right : Option (Grid 12) := box27686_14_gram812_rightRows.map Grid.ofRows
theorem box27686_14_gram812_right_eq : splitChild? row27686Orientation.signs box27686_14_gram786_right 0 0 3 7 (98866445962621) true = box27686_14_gram812_right := by decide +kernel

theorem box27686_14_gram843_run : box27686_14_gram539_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram539_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram539_right

def box27686_14_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram539_right 0 0 3 7 (62969043803326) false).map Grid.toRows)
def box27686_14_gram843_left : Option (Grid 12) := box27686_14_gram843_leftRows.map Grid.ofRows
theorem box27686_14_gram843_left_eq : splitChild? row27686Orientation.signs box27686_14_gram539_right 0 0 3 7 (62969043803326) false = box27686_14_gram843_left := by decide +kernel

def box27686_14_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram539_right 0 0 3 7 (62969043803326) true).map Grid.toRows)
def box27686_14_gram843_right : Option (Grid 12) := box27686_14_gram843_rightRows.map Grid.ofRows
theorem box27686_14_gram843_right_eq : splitChild? row27686Orientation.signs box27686_14_gram539_right 0 0 3 7 (62969043803326) true = box27686_14_gram843_right := by decide +kernel

theorem box27686_14_gram844_run : box27686_14_gram843_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram843_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram843_left

def box27686_14_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram843_left 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram844_left : Option (Grid 12) := box27686_14_gram844_leftRows.map Grid.ofRows
theorem box27686_14_gram844_left_eq : splitChild? row27686Orientation.signs box27686_14_gram843_left 0 0 1 7 (-67499614214713) false = box27686_14_gram844_left := by decide +kernel

def box27686_14_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram843_left 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram844_right : Option (Grid 12) := box27686_14_gram844_rightRows.map Grid.ofRows
theorem box27686_14_gram844_right_eq : splitChild? row27686Orientation.signs box27686_14_gram843_left 0 0 1 7 (-67499614214713) true = box27686_14_gram844_right := by decide +kernel

theorem box27686_14_gram845_run : box27686_14_gram844_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram844_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram844_left

def box27686_14_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram844_left 0 0 1 10 (160205639698576) false).map Grid.toRows)
def box27686_14_gram845_left : Option (Grid 12) := box27686_14_gram845_leftRows.map Grid.ofRows
theorem box27686_14_gram845_left_eq : splitChild? row27686Orientation.signs box27686_14_gram844_left 0 0 1 10 (160205639698576) false = box27686_14_gram845_left := by decide +kernel

def box27686_14_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram844_left 0 0 1 10 (160205639698576) true).map Grid.toRows)
def box27686_14_gram845_right : Option (Grid 12) := box27686_14_gram845_rightRows.map Grid.ofRows
theorem box27686_14_gram845_right_eq : splitChild? row27686Orientation.signs box27686_14_gram844_left 0 0 1 10 (160205639698576) true = box27686_14_gram845_right := by decide +kernel

def box27686_14_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram845_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_14_gram846_run0 : Option (Grid 12) := box27686_14_gram846_run0Rows.map Grid.ofRows
theorem box27686_14_gram846_run0_eq : (box27686_14_gram845_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_14_gram846_run0 := by decide +kernel

theorem box27686_14_gram846_run : box27686_14_gram845_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_14_gram846_run0 :=
  box27686_14_gram846_run0_eq

def box27686_14_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
def box27686_14_gram846_left : Option (Grid 12) := box27686_14_gram846_leftRows.map Grid.ofRows
theorem box27686_14_gram846_left_eq : splitChild? row27686Orientation.signs box27686_14_gram846_run0 0 0 3 7 (39037442363796) false = box27686_14_gram846_left := by decide +kernel

def box27686_14_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
def box27686_14_gram846_right : Option (Grid 12) := box27686_14_gram846_rightRows.map Grid.ofRows
theorem box27686_14_gram846_right_eq : splitChild? row27686Orientation.signs box27686_14_gram846_run0 0 0 3 7 (39037442363796) true = box27686_14_gram846_right := by decide +kernel

theorem box27686_14_gram847_run : box27686_14_gram846_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram846_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram846_left

def box27686_14_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram847_left : Option (Grid 12) := box27686_14_gram847_leftRows.map Grid.ofRows
theorem box27686_14_gram847_left_eq : splitChild? row27686Orientation.signs box27686_14_gram846_left 0 0 1 7 (-90676120585679) false = box27686_14_gram847_left := by decide +kernel

def box27686_14_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram847_right : Option (Grid 12) := box27686_14_gram847_rightRows.map Grid.ofRows
theorem box27686_14_gram847_right_eq : splitChild? row27686Orientation.signs box27686_14_gram846_left 0 0 1 7 (-90676120585679) true = box27686_14_gram847_right := by decide +kernel

def box27686_14_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram847_right.bind (run row27686Orientation.signs 5 0x9230437143a7a471a371))).map Grid.toRows)
def box27686_14_gram873_run0 : Option (Grid 12) := box27686_14_gram873_run0Rows.map Grid.ofRows
theorem box27686_14_gram873_run0_eq : (box27686_14_gram847_right.bind (run row27686Orientation.signs 5 0x9230437143a7a471a371)) = box27686_14_gram873_run0 := by decide +kernel

theorem box27686_14_gram873_run : box27686_14_gram847_right.bind (run row27686Orientation.signs 5 0x9230437143a7a471a371) = box27686_14_gram873_run0 :=
  box27686_14_gram873_run0_eq

def box27686_14_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram873_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram873_left : Option (Grid 12) := box27686_14_gram873_leftRows.map Grid.ofRows
theorem box27686_14_gram873_left_eq : splitChild? row27686Orientation.signs box27686_14_gram873_run0 0 0 1 10 (137029133327610) false = box27686_14_gram873_left := by decide +kernel

def box27686_14_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram873_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram873_right : Option (Grid 12) := box27686_14_gram873_rightRows.map Grid.ofRows
theorem box27686_14_gram873_right_eq : splitChild? row27686Orientation.signs box27686_14_gram873_run0 0 0 1 10 (137029133327610) true = box27686_14_gram873_right := by decide +kernel

theorem box27686_14_gram902_run : box27686_14_gram846_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram846_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram846_right

def box27686_14_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram902_left : Option (Grid 12) := box27686_14_gram902_leftRows.map Grid.ofRows
theorem box27686_14_gram902_left_eq : splitChild? row27686Orientation.signs box27686_14_gram846_right 0 0 1 7 (-90676120585679) false = box27686_14_gram902_left := by decide +kernel

def box27686_14_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram846_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram902_right : Option (Grid 12) := box27686_14_gram902_rightRows.map Grid.ofRows
theorem box27686_14_gram902_right_eq : splitChild? row27686Orientation.signs box27686_14_gram846_right 0 0 1 7 (-90676120585679) true = box27686_14_gram902_right := by decide +kernel

def box27686_14_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram902_right.bind (run row27686Orientation.signs 6 0x923043a7a974a471a3717031))).map Grid.toRows)
def box27686_14_gram920_run0 : Option (Grid 12) := box27686_14_gram920_run0Rows.map Grid.ofRows
theorem box27686_14_gram920_run0_eq : (box27686_14_gram902_right.bind (run row27686Orientation.signs 6 0x923043a7a974a471a3717031)) = box27686_14_gram920_run0 := by decide +kernel

theorem box27686_14_gram920_run : box27686_14_gram902_right.bind (run row27686Orientation.signs 6 0x923043a7a974a471a3717031) = box27686_14_gram920_run0 :=
  box27686_14_gram920_run0_eq

def box27686_14_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram920_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram920_left : Option (Grid 12) := box27686_14_gram920_leftRows.map Grid.ofRows
theorem box27686_14_gram920_left_eq : splitChild? row27686Orientation.signs box27686_14_gram920_run0 0 0 1 10 (137029133327610) false = box27686_14_gram920_left := by decide +kernel

def box27686_14_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram920_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram920_right : Option (Grid 12) := box27686_14_gram920_rightRows.map Grid.ofRows
theorem box27686_14_gram920_right_eq : splitChild? row27686Orientation.signs box27686_14_gram920_run0 0 0 1 10 (137029133327610) true = box27686_14_gram920_right := by decide +kernel

def box27686_14_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram845_right.bind (run row27686Orientation.signs 2 0xa471a351))).map Grid.toRows)
def box27686_14_gram945_run0 : Option (Grid 12) := box27686_14_gram945_run0Rows.map Grid.ofRows
theorem box27686_14_gram945_run0_eq : (box27686_14_gram845_right.bind (run row27686Orientation.signs 2 0xa471a351)) = box27686_14_gram945_run0 := by decide +kernel

theorem box27686_14_gram945_run : box27686_14_gram845_right.bind (run row27686Orientation.signs 2 0xa471a351) = box27686_14_gram945_run0 :=
  box27686_14_gram945_run0_eq

def box27686_14_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram945_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
def box27686_14_gram945_left : Option (Grid 12) := box27686_14_gram945_leftRows.map Grid.ofRows
theorem box27686_14_gram945_left_eq : splitChild? row27686Orientation.signs box27686_14_gram945_run0 0 0 3 7 (39037442363796) false = box27686_14_gram945_left := by decide +kernel

def box27686_14_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram945_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
def box27686_14_gram945_right : Option (Grid 12) := box27686_14_gram945_rightRows.map Grid.ofRows
theorem box27686_14_gram945_right_eq : splitChild? row27686Orientation.signs box27686_14_gram945_run0 0 0 3 7 (39037442363796) true = box27686_14_gram945_right := by decide +kernel

def box27686_14_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram945_left.bind (run row27686Orientation.signs 1 0x43a7))).map Grid.toRows)
def box27686_14_gram946_run0 : Option (Grid 12) := box27686_14_gram946_run0Rows.map Grid.ofRows
theorem box27686_14_gram946_run0_eq : (box27686_14_gram945_left.bind (run row27686Orientation.signs 1 0x43a7)) = box27686_14_gram946_run0 := by decide +kernel

theorem box27686_14_gram946_run : box27686_14_gram945_left.bind (run row27686Orientation.signs 1 0x43a7) = box27686_14_gram946_run0 :=
  box27686_14_gram946_run0_eq

def box27686_14_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram946_run0 0 0 1 10 (183382146069542) false).map Grid.toRows)
def box27686_14_gram946_left : Option (Grid 12) := box27686_14_gram946_leftRows.map Grid.ofRows
theorem box27686_14_gram946_left_eq : splitChild? row27686Orientation.signs box27686_14_gram946_run0 0 0 1 10 (183382146069542) false = box27686_14_gram946_left := by decide +kernel

def box27686_14_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram946_run0 0 0 1 10 (183382146069542) true).map Grid.toRows)
def box27686_14_gram946_right : Option (Grid 12) := box27686_14_gram946_rightRows.map Grid.ofRows
theorem box27686_14_gram946_right_eq : splitChild? row27686Orientation.signs box27686_14_gram946_run0 0 0 1 10 (183382146069542) true = box27686_14_gram946_right := by decide +kernel

def box27686_14_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram946_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
def box27686_14_gram947_run0 : Option (Grid 12) := box27686_14_gram947_run0Rows.map Grid.ofRows
theorem box27686_14_gram947_run0_eq : (box27686_14_gram946_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_14_gram947_run0 := by decide +kernel

theorem box27686_14_gram947_run : box27686_14_gram946_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_14_gram947_run0 :=
  box27686_14_gram947_run0_eq

def box27686_14_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram947_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram947_left : Option (Grid 12) := box27686_14_gram947_leftRows.map Grid.ofRows
theorem box27686_14_gram947_left_eq : splitChild? row27686Orientation.signs box27686_14_gram947_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram947_left := by decide +kernel

def box27686_14_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram947_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram947_right : Option (Grid 12) := box27686_14_gram947_rightRows.map Grid.ofRows
theorem box27686_14_gram947_right_eq : splitChild? row27686Orientation.signs box27686_14_gram947_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram947_right := by decide +kernel

theorem box27686_14_gram984_run : box27686_14_gram844_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram844_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram844_right

def box27686_14_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram844_right 0 0 1 10 (160188972567727) false).map Grid.toRows)
def box27686_14_gram984_left : Option (Grid 12) := box27686_14_gram984_leftRows.map Grid.ofRows
theorem box27686_14_gram984_left_eq : splitChild? row27686Orientation.signs box27686_14_gram844_right 0 0 1 10 (160188972567727) false = box27686_14_gram984_left := by decide +kernel

def box27686_14_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram844_right 0 0 1 10 (160188972567727) true).map Grid.toRows)
def box27686_14_gram984_right : Option (Grid 12) := box27686_14_gram984_rightRows.map Grid.ofRows
theorem box27686_14_gram984_right_eq : splitChild? row27686Orientation.signs box27686_14_gram844_right 0 0 1 10 (160188972567727) true = box27686_14_gram984_right := by decide +kernel

theorem box27686_14_gram985_run : box27686_14_gram984_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram984_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram984_left

def box27686_14_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram984_left 0 0 3 7 (39037442363796) false).map Grid.toRows)
def box27686_14_gram985_left : Option (Grid 12) := box27686_14_gram985_leftRows.map Grid.ofRows
theorem box27686_14_gram985_left_eq : splitChild? row27686Orientation.signs box27686_14_gram984_left 0 0 3 7 (39037442363796) false = box27686_14_gram985_left := by decide +kernel

def box27686_14_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram984_left 0 0 3 7 (39037442363796) true).map Grid.toRows)
def box27686_14_gram985_right : Option (Grid 12) := box27686_14_gram985_rightRows.map Grid.ofRows
theorem box27686_14_gram985_right_eq : splitChild? row27686Orientation.signs box27686_14_gram984_left 0 0 3 7 (39037442363796) true = box27686_14_gram985_right := by decide +kernel

def box27686_14_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram985_left.bind (run row27686Orientation.signs 5 0x21302173327070327031))).map Grid.toRows)
def box27686_14_gram986_run0 : Option (Grid 12) := box27686_14_gram986_run0Rows.map Grid.ofRows
theorem box27686_14_gram986_run0_eq : (box27686_14_gram985_left.bind (run row27686Orientation.signs 5 0x21302173327070327031)) = box27686_14_gram986_run0 := by decide +kernel

theorem box27686_14_gram986_run : box27686_14_gram985_left.bind (run row27686Orientation.signs 5 0x21302173327070327031) = box27686_14_gram986_run0 :=
  box27686_14_gram986_run0_eq

def box27686_14_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram986_run0 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram986_left : Option (Grid 12) := box27686_14_gram986_leftRows.map Grid.ofRows
theorem box27686_14_gram986_left_eq : splitChild? row27686Orientation.signs box27686_14_gram986_run0 0 0 1 7 (-44323107843747) false = box27686_14_gram986_left := by decide +kernel

def box27686_14_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram986_run0 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram986_right : Option (Grid 12) := box27686_14_gram986_rightRows.map Grid.ofRows
theorem box27686_14_gram986_right_eq : splitChild? row27686Orientation.signs box27686_14_gram986_run0 0 0 1 7 (-44323107843747) true = box27686_14_gram986_right := by decide +kernel

def box27686_14_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram986_left.bind (run row27686Orientation.signs 7 0x9230321021732130321021733210))).map Grid.toRows)
def box27686_14_gram987_run0 : Option (Grid 12) := box27686_14_gram987_run0Rows.map Grid.ofRows
theorem box27686_14_gram987_run0_eq : (box27686_14_gram986_left.bind (run row27686Orientation.signs 7 0x9230321021732130321021733210)) = box27686_14_gram987_run0 := by decide +kernel

theorem box27686_14_gram987_run : box27686_14_gram986_left.bind (run row27686Orientation.signs 7 0x9230321021732130321021733210) = box27686_14_gram987_run0 :=
  box27686_14_gram987_run0_eq

def box27686_14_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram987_run0 0 0 1 10 (137020799762185) false).map Grid.toRows)
def box27686_14_gram987_left : Option (Grid 12) := box27686_14_gram987_leftRows.map Grid.ofRows
theorem box27686_14_gram987_left_eq : splitChild? row27686Orientation.signs box27686_14_gram987_run0 0 0 1 10 (137020799762185) false = box27686_14_gram987_left := by decide +kernel

def box27686_14_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram987_run0 0 0 1 10 (137020799762185) true).map Grid.toRows)
def box27686_14_gram987_right : Option (Grid 12) := box27686_14_gram987_rightRows.map Grid.ofRows
theorem box27686_14_gram987_right_eq : splitChild? row27686Orientation.signs box27686_14_gram987_run0 0 0 1 10 (137020799762185) true = box27686_14_gram987_right := by decide +kernel

theorem box27686_14_gram1025_run : box27686_14_gram985_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram985_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram985_right

def box27686_14_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram985_right 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram1025_left : Option (Grid 12) := box27686_14_gram1025_leftRows.map Grid.ofRows
theorem box27686_14_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_14_gram985_right 0 0 1 7 (-44323107843747) false = box27686_14_gram1025_left := by decide +kernel

def box27686_14_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram985_right 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram1025_right : Option (Grid 12) := box27686_14_gram1025_rightRows.map Grid.ofRows
theorem box27686_14_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_14_gram985_right 0 0 1 7 (-44323107843747) true = box27686_14_gram1025_right := by decide +kernel

def box27686_14_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1025_left.bind (run row27686Orientation.signs 2 0x92302130))).map Grid.toRows)
def box27686_14_gram1026_run0 : Option (Grid 12) := box27686_14_gram1026_run0Rows.map Grid.ofRows
theorem box27686_14_gram1026_run0_eq : (box27686_14_gram1025_left.bind (run row27686Orientation.signs 2 0x92302130)) = box27686_14_gram1026_run0 := by decide +kernel

theorem box27686_14_gram1026_run : box27686_14_gram1025_left.bind (run row27686Orientation.signs 2 0x92302130) = box27686_14_gram1026_run0 :=
  box27686_14_gram1026_run0_eq

def box27686_14_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1026_run0 0 0 1 10 (137020799762185) false).map Grid.toRows)
def box27686_14_gram1026_left : Option (Grid 12) := box27686_14_gram1026_leftRows.map Grid.ofRows
theorem box27686_14_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1026_run0 0 0 1 10 (137020799762185) false = box27686_14_gram1026_left := by decide +kernel

def box27686_14_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1026_run0 0 0 1 10 (137020799762185) true).map Grid.toRows)
def box27686_14_gram1026_right : Option (Grid 12) := box27686_14_gram1026_rightRows.map Grid.ofRows
theorem box27686_14_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1026_run0 0 0 1 10 (137020799762185) true = box27686_14_gram1026_right := by decide +kernel

def box27686_14_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1026_right.bind (run row27686Orientation.signs 4 0x87a175a1a471a931))).map Grid.toRows)
def box27686_14_gram1042_run0 : Option (Grid 12) := box27686_14_gram1042_run0Rows.map Grid.ofRows
theorem box27686_14_gram1042_run0_eq : (box27686_14_gram1026_right.bind (run row27686Orientation.signs 4 0x87a175a1a471a931)) = box27686_14_gram1042_run0 := by decide +kernel

theorem box27686_14_gram1042_run : box27686_14_gram1026_right.bind (run row27686Orientation.signs 4 0x87a175a1a471a931) = box27686_14_gram1042_run0 :=
  box27686_14_gram1042_run0_eq

def box27686_14_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1042_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
def box27686_14_gram1042_left : Option (Grid 12) := box27686_14_gram1042_leftRows.map Grid.ofRows
theorem box27686_14_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1042_run0 0 0 3 7 (51003243083561) false = box27686_14_gram1042_left := by decide +kernel

def box27686_14_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1042_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
def box27686_14_gram1042_right : Option (Grid 12) := box27686_14_gram1042_rightRows.map Grid.ofRows
theorem box27686_14_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1042_run0 0 0 3 7 (51003243083561) true = box27686_14_gram1042_right := by decide +kernel

def box27686_14_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1025_right.bind (run row27686Orientation.signs 16 0x2173765321303210217363729230213032102173213032102173213032102173))).map Grid.toRows)
def box27686_14_gram1057_run0 : Option (Grid 12) := box27686_14_gram1057_run0Rows.map Grid.ofRows
theorem box27686_14_gram1057_run0_eq : (box27686_14_gram1025_right.bind (run row27686Orientation.signs 16 0x2173765321303210217363729230213032102173213032102173213032102173)) = box27686_14_gram1057_run0 := by decide +kernel

theorem box27686_14_gram1057_run : box27686_14_gram1025_right.bind (run row27686Orientation.signs 16 0x2173765321303210217363729230213032102173213032102173213032102173) = box27686_14_gram1057_run0 :=
  box27686_14_gram1057_run0_eq

def box27686_14_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1057_run0 0 0 1 10 (137020799762185) false).map Grid.toRows)
def box27686_14_gram1057_left : Option (Grid 12) := box27686_14_gram1057_leftRows.map Grid.ofRows
theorem box27686_14_gram1057_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1057_run0 0 0 1 10 (137020799762185) false = box27686_14_gram1057_left := by decide +kernel

def box27686_14_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1057_run0 0 0 1 10 (137020799762185) true).map Grid.toRows)
def box27686_14_gram1057_right : Option (Grid 12) := box27686_14_gram1057_rightRows.map Grid.ofRows
theorem box27686_14_gram1057_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1057_run0 0 0 1 10 (137020799762185) true = box27686_14_gram1057_right := by decide +kernel

theorem box27686_14_gram1099_run : box27686_14_gram843_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram843_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram843_right

def box27686_14_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram843_right 0 0 1 7 (-67499614214713) false).map Grid.toRows)
def box27686_14_gram1099_left : Option (Grid 12) := box27686_14_gram1099_leftRows.map Grid.ofRows
theorem box27686_14_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_14_gram843_right 0 0 1 7 (-67499614214713) false = box27686_14_gram1099_left := by decide +kernel

def box27686_14_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram843_right 0 0 1 7 (-67499614214713) true).map Grid.toRows)
def box27686_14_gram1099_right : Option (Grid 12) := box27686_14_gram1099_rightRows.map Grid.ofRows
theorem box27686_14_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_14_gram843_right 0 0 1 7 (-67499614214713) true = box27686_14_gram1099_right := by decide +kernel

theorem box27686_14_gram1100_run : box27686_14_gram1099_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1099_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1099_left

def box27686_14_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1099_left 0 0 1 10 (160205639698576) false).map Grid.toRows)
def box27686_14_gram1100_left : Option (Grid 12) := box27686_14_gram1100_leftRows.map Grid.ofRows
theorem box27686_14_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1099_left 0 0 1 10 (160205639698576) false = box27686_14_gram1100_left := by decide +kernel

def box27686_14_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1099_left 0 0 1 10 (160205639698576) true).map Grid.toRows)
def box27686_14_gram1100_right : Option (Grid 12) := box27686_14_gram1100_rightRows.map Grid.ofRows
theorem box27686_14_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1099_left 0 0 1 10 (160205639698576) true = box27686_14_gram1100_right := by decide +kernel

theorem box27686_14_gram1101_run : box27686_14_gram1100_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1100_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1100_left

def box27686_14_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1100_left 0 0 3 7 (86900645242856) false).map Grid.toRows)
def box27686_14_gram1101_left : Option (Grid 12) := box27686_14_gram1101_leftRows.map Grid.ofRows
theorem box27686_14_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1100_left 0 0 3 7 (86900645242856) false = box27686_14_gram1101_left := by decide +kernel

def box27686_14_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1100_left 0 0 3 7 (86900645242856) true).map Grid.toRows)
def box27686_14_gram1101_right : Option (Grid 12) := box27686_14_gram1101_rightRows.map Grid.ofRows
theorem box27686_14_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1100_left 0 0 3 7 (86900645242856) true = box27686_14_gram1101_right := by decide +kernel

theorem box27686_14_gram1102_run : box27686_14_gram1101_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1101_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1101_left

def box27686_14_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1101_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
def box27686_14_gram1102_left : Option (Grid 12) := box27686_14_gram1102_leftRows.map Grid.ofRows
theorem box27686_14_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1101_left 0 0 1 7 (-90676120585679) false = box27686_14_gram1102_left := by decide +kernel

def box27686_14_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1101_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
def box27686_14_gram1102_right : Option (Grid 12) := box27686_14_gram1102_rightRows.map Grid.ofRows
theorem box27686_14_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1101_left 0 0 1 7 (-90676120585679) true = box27686_14_gram1102_right := by decide +kernel

def box27686_14_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1102_right.bind (run row27686Orientation.signs 10 0x43515471a9419541543175a1a471437197317031))).map Grid.toRows)
def box27686_14_gram1108_run0 : Option (Grid 12) := box27686_14_gram1108_run0Rows.map Grid.ofRows
theorem box27686_14_gram1108_run0_eq : (box27686_14_gram1102_right.bind (run row27686Orientation.signs 10 0x43515471a9419541543175a1a471437197317031)) = box27686_14_gram1108_run0 := by decide +kernel

theorem box27686_14_gram1108_run : box27686_14_gram1102_right.bind (run row27686Orientation.signs 10 0x43515471a9419541543175a1a471437197317031) = box27686_14_gram1108_run0 :=
  box27686_14_gram1108_run0_eq

def box27686_14_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1108_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram1108_left : Option (Grid 12) := box27686_14_gram1108_leftRows.map Grid.ofRows
theorem box27686_14_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1108_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1108_left := by decide +kernel

def box27686_14_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1108_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram1108_right : Option (Grid 12) := box27686_14_gram1108_rightRows.map Grid.ofRows
theorem box27686_14_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1108_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1108_right := by decide +kernel

theorem box27686_14_gram1159_run : box27686_14_gram1099_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1099_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1099_right

def box27686_14_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1099_right 0 0 1 10 (160205639698576) false).map Grid.toRows)
def box27686_14_gram1159_left : Option (Grid 12) := box27686_14_gram1159_leftRows.map Grid.ofRows
theorem box27686_14_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1099_right 0 0 1 10 (160205639698576) false = box27686_14_gram1159_left := by decide +kernel

def box27686_14_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1099_right 0 0 1 10 (160205639698576) true).map Grid.toRows)
def box27686_14_gram1159_right : Option (Grid 12) := box27686_14_gram1159_rightRows.map Grid.ofRows
theorem box27686_14_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1099_right 0 0 1 10 (160205639698576) true = box27686_14_gram1159_right := by decide +kernel

theorem box27686_14_gram1160_run : box27686_14_gram1159_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1159_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1159_left

def box27686_14_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1159_left 0 0 3 7 (86900645242856) false).map Grid.toRows)
def box27686_14_gram1160_left : Option (Grid 12) := box27686_14_gram1160_leftRows.map Grid.ofRows
theorem box27686_14_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1159_left 0 0 3 7 (86900645242856) false = box27686_14_gram1160_left := by decide +kernel

def box27686_14_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1159_left 0 0 3 7 (86900645242856) true).map Grid.toRows)
def box27686_14_gram1160_right : Option (Grid 12) := box27686_14_gram1160_rightRows.map Grid.ofRows
theorem box27686_14_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1159_left 0 0 3 7 (86900645242856) true = box27686_14_gram1160_right := by decide +kernel

theorem box27686_14_gram1161_run : box27686_14_gram1160_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1160_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1160_left

def box27686_14_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1160_left 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram1161_left : Option (Grid 12) := box27686_14_gram1161_leftRows.map Grid.ofRows
theorem box27686_14_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1160_left 0 0 1 7 (-44323107843747) false = box27686_14_gram1161_left := by decide +kernel

def box27686_14_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1160_left 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram1161_right : Option (Grid 12) := box27686_14_gram1161_rightRows.map Grid.ofRows
theorem box27686_14_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1160_left 0 0 1 7 (-44323107843747) true = box27686_14_gram1161_right := by decide +kernel

theorem box27686_14_gram1162_run : box27686_14_gram1161_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1161_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1161_left

def box27686_14_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1161_left 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram1162_left : Option (Grid 12) := box27686_14_gram1162_leftRows.map Grid.ofRows
theorem box27686_14_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1161_left 0 0 1 10 (137029133327610) false = box27686_14_gram1162_left := by decide +kernel

def box27686_14_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1161_left 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram1162_right : Option (Grid 12) := box27686_14_gram1162_rightRows.map Grid.ofRows
theorem box27686_14_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1161_left 0 0 1 10 (137029133327610) true = box27686_14_gram1162_right := by decide +kernel

theorem box27686_14_gram1222_run : box27686_14_gram1160_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1160_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1160_right

def box27686_14_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1160_right 0 0 1 7 (-44323107843747) false).map Grid.toRows)
def box27686_14_gram1222_left : Option (Grid 12) := box27686_14_gram1222_leftRows.map Grid.ofRows
theorem box27686_14_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1160_right 0 0 1 7 (-44323107843747) false = box27686_14_gram1222_left := by decide +kernel

def box27686_14_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1160_right 0 0 1 7 (-44323107843747) true).map Grid.toRows)
def box27686_14_gram1222_right : Option (Grid 12) := box27686_14_gram1222_rightRows.map Grid.ofRows
theorem box27686_14_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1160_right 0 0 1 7 (-44323107843747) true = box27686_14_gram1222_right := by decide +kernel

def box27686_14_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1222_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_14_gram1223_run0 : Option (Grid 12) := box27686_14_gram1223_run0Rows.map Grid.ofRows
theorem box27686_14_gram1223_run0_eq : (box27686_14_gram1222_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram1223_run0 := by decide +kernel

theorem box27686_14_gram1223_run : box27686_14_gram1222_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram1223_run0 :=
  box27686_14_gram1223_run0_eq

def box27686_14_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1223_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
def box27686_14_gram1223_left : Option (Grid 12) := box27686_14_gram1223_leftRows.map Grid.ofRows
theorem box27686_14_gram1223_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1223_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1223_left := by decide +kernel

def box27686_14_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1223_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
def box27686_14_gram1223_right : Option (Grid 12) := box27686_14_gram1223_rightRows.map Grid.ofRows
theorem box27686_14_gram1223_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1223_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1223_right := by decide +kernel

theorem box27686_14_gram1282_run : box27686_14_gram458_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram458_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram458_right

def box27686_14_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram458_right 0 0 1 10 (113852626956644) false).map Grid.toRows)
def box27686_14_gram1282_left : Option (Grid 12) := box27686_14_gram1282_leftRows.map Grid.ofRows
theorem box27686_14_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_14_gram458_right 0 0 1 10 (113852626956644) false = box27686_14_gram1282_left := by decide +kernel

def box27686_14_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram458_right 0 0 1 10 (113852626956644) true).map Grid.toRows)
def box27686_14_gram1282_right : Option (Grid 12) := box27686_14_gram1282_rightRows.map Grid.ofRows
theorem box27686_14_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_14_gram458_right 0 0 1 10 (113852626956644) true = box27686_14_gram1282_right := by decide +kernel

theorem box27686_14_gram1283_run : box27686_14_gram1282_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1282_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1282_left

def box27686_14_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1282_left 0 0 1 7 (-85861951515212) false).map Grid.toRows)
def box27686_14_gram1283_left : Option (Grid 12) := box27686_14_gram1283_leftRows.map Grid.ofRows
theorem box27686_14_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1282_left 0 0 1 7 (-85861951515212) false = box27686_14_gram1283_left := by decide +kernel

def box27686_14_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1282_left 0 0 1 7 (-85861951515212) true).map Grid.toRows)
def box27686_14_gram1283_right : Option (Grid 12) := box27686_14_gram1283_rightRows.map Grid.ofRows
theorem box27686_14_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1282_left 0 0 1 7 (-85861951515212) true = box27686_14_gram1283_right := by decide +kernel

theorem box27686_14_gram1285_run : box27686_14_gram1283_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1283_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1283_right

def box27686_14_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1283_right 0 0 3 7 (158695449561448) false).map Grid.toRows)
def box27686_14_gram1285_left : Option (Grid 12) := box27686_14_gram1285_leftRows.map Grid.ofRows
theorem box27686_14_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1283_right 0 0 3 7 (158695449561448) false = box27686_14_gram1285_left := by decide +kernel

def box27686_14_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1283_right 0 0 3 7 (158695449561448) true).map Grid.toRows)
def box27686_14_gram1285_right : Option (Grid 12) := box27686_14_gram1285_rightRows.map Grid.ofRows
theorem box27686_14_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1283_right 0 0 3 7 (158695449561448) true = box27686_14_gram1285_right := by decide +kernel

theorem box27686_14_gram1286_run : box27686_14_gram1285_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1285_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1285_left

def box27686_14_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1285_left 0 0 1 10 (67499614214712) false).map Grid.toRows)
def box27686_14_gram1286_left : Option (Grid 12) := box27686_14_gram1286_leftRows.map Grid.ofRows
theorem box27686_14_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1285_left 0 0 1 10 (67499614214712) false = box27686_14_gram1286_left := by decide +kernel

def box27686_14_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1285_left 0 0 1 10 (67499614214712) true).map Grid.toRows)
def box27686_14_gram1286_right : Option (Grid 12) := box27686_14_gram1286_rightRows.map Grid.ofRows
theorem box27686_14_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1285_left 0 0 1 10 (67499614214712) true = box27686_14_gram1286_right := by decide +kernel

def box27686_14_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1286_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_14_gram1298_run0 : Option (Grid 12) := box27686_14_gram1298_run0Rows.map Grid.ofRows
theorem box27686_14_gram1298_run0_eq : (box27686_14_gram1286_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_14_gram1298_run0 := by decide +kernel

theorem box27686_14_gram1298_run : box27686_14_gram1286_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_14_gram1298_run0 :=
  box27686_14_gram1298_run0_eq

def box27686_14_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1298_run0 0 0 1 7 (-53504276493996) false).map Grid.toRows)
def box27686_14_gram1298_left : Option (Grid 12) := box27686_14_gram1298_leftRows.map Grid.ofRows
theorem box27686_14_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1298_run0 0 0 1 7 (-53504276493996) false = box27686_14_gram1298_left := by decide +kernel

def box27686_14_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1298_run0 0 0 1 7 (-53504276493996) true).map Grid.toRows)
def box27686_14_gram1298_right : Option (Grid 12) := box27686_14_gram1298_rightRows.map Grid.ofRows
theorem box27686_14_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1298_run0 0 0 1 7 (-53504276493996) true = box27686_14_gram1298_right := by decide +kernel

def box27686_14_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1298_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
def box27686_14_gram1304_run0 : Option (Grid 12) := box27686_14_gram1304_run0Rows.map Grid.ofRows
theorem box27686_14_gram1304_run0_eq : (box27686_14_gram1298_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_14_gram1304_run0 := by decide +kernel

theorem box27686_14_gram1304_run : box27686_14_gram1298_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_14_gram1304_run0 :=
  box27686_14_gram1304_run0_eq

def box27686_14_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1304_run0 0 0 3 7 (134763848121917) false).map Grid.toRows)
def box27686_14_gram1304_left : Option (Grid 12) := box27686_14_gram1304_leftRows.map Grid.ofRows
theorem box27686_14_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1304_run0 0 0 3 7 (134763848121917) false = box27686_14_gram1304_left := by decide +kernel

def box27686_14_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1304_run0 0 0 3 7 (134763848121917) true).map Grid.toRows)
def box27686_14_gram1304_right : Option (Grid 12) := box27686_14_gram1304_rightRows.map Grid.ofRows
theorem box27686_14_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1304_run0 0 0 3 7 (134763848121917) true = box27686_14_gram1304_right := by decide +kernel

theorem box27686_14_gram1305_run : box27686_14_gram1304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1304_left

def box27686_14_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1304_left 0 0 1 10 (90676120585678) false).map Grid.toRows)
def box27686_14_gram1305_left : Option (Grid 12) := box27686_14_gram1305_leftRows.map Grid.ofRows
theorem box27686_14_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1304_left 0 0 1 10 (90676120585678) false = box27686_14_gram1305_left := by decide +kernel

def box27686_14_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1304_left 0 0 1 10 (90676120585678) true).map Grid.toRows)
def box27686_14_gram1305_right : Option (Grid 12) := box27686_14_gram1305_rightRows.map Grid.ofRows
theorem box27686_14_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1304_left 0 0 1 10 (90676120585678) true = box27686_14_gram1305_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
