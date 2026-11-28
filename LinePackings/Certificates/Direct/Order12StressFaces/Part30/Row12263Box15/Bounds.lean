module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12263_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12263_15_start : Option (Grid 12) := box12263_15_startRows.map Grid.ofRows
theorem box12263_15_start_eq : (some (angleStart row12263Pattern row12263Cuts (209329421742506, 209698857649439))) = box12263_15_start := by decide +kernel

def box12263_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_start.bind (run row12263Orientation.signs 12 0x2130321021303210213032102130649792b672b6b976a974))).map Grid.toRows)
def box12263_15_gram0_run0 : Option (Grid 12) := box12263_15_gram0_run0Rows.map Grid.ofRows
theorem box12263_15_gram0_run0_eq : (box12263_15_start.bind (run row12263Orientation.signs 12 0x2130321021303210213032102130649792b672b6b976a974)) = box12263_15_gram0_run0 := by decide +kernel

theorem box12263_15_gram0_run : box12263_15_start.bind (run row12263Orientation.signs 12 0x2130321021303210213032102130649792b672b6b976a974) = box12263_15_gram0_run0 :=
  box12263_15_gram0_run0_eq

def box12263_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_run0 0 0 6 8 (-119787614801521) false).map Grid.toRows)
def box12263_15_gram0_left : Option (Grid 12) := box12263_15_gram0_leftRows.map Grid.ofRows
theorem box12263_15_gram0_left_eq : splitChild? row12263Orientation.signs box12263_15_gram0_run0 0 0 6 8 (-119787614801521) false = box12263_15_gram0_left := by decide +kernel

def box12263_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_run0 0 0 6 8 (-119787614801521) true).map Grid.toRows)
def box12263_15_gram0_right : Option (Grid 12) := box12263_15_gram0_rightRows.map Grid.ofRows
theorem box12263_15_gram0_right_eq : splitChild? row12263Orientation.signs box12263_15_gram0_run0 0 0 6 8 (-119787614801521) true = box12263_15_gram0_right := by decide +kernel

theorem box12263_15_gram22_run : box12263_15_gram0_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram0_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram0_right

def box12263_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_right 0 0 8 11 (-119787614801521) false).map Grid.toRows)
def box12263_15_gram22_left : Option (Grid 12) := box12263_15_gram22_leftRows.map Grid.ofRows
theorem box12263_15_gram22_left_eq : splitChild? row12263Orientation.signs box12263_15_gram0_right 0 0 8 11 (-119787614801521) false = box12263_15_gram22_left := by decide +kernel

def box12263_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_right 0 0 8 11 (-119787614801521) true).map Grid.toRows)
def box12263_15_gram22_right : Option (Grid 12) := box12263_15_gram22_rightRows.map Grid.ofRows
theorem box12263_15_gram22_right_eq : splitChild? row12263Orientation.signs box12263_15_gram0_right 0 0 8 11 (-119787614801521) true = box12263_15_gram22_right := by decide +kernel

theorem box12263_15_gram23_run : box12263_15_gram22_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram22_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram22_left

def box12263_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram22_left 0 0 6 8 (-74831993377562) false).map Grid.toRows)
def box12263_15_gram23_left : Option (Grid 12) := box12263_15_gram23_leftRows.map Grid.ofRows
theorem box12263_15_gram23_left_eq : splitChild? row12263Orientation.signs box12263_15_gram22_left 0 0 6 8 (-74831993377562) false = box12263_15_gram23_left := by decide +kernel

def box12263_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram22_left 0 0 6 8 (-74831993377562) true).map Grid.toRows)
def box12263_15_gram23_right : Option (Grid 12) := box12263_15_gram23_rightRows.map Grid.ofRows
theorem box12263_15_gram23_right_eq : splitChild? row12263Orientation.signs box12263_15_gram22_left 0 0 6 8 (-74831993377562) true = box12263_15_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
